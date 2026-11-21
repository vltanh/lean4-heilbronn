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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmppm

/-! The scalar contradiction of the CR/SH route BoundsRppmpmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmppmm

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,9) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((89389895067/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2208778347/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-20259464013/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4153124981/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1709927001/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-11205676143/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((18514363441/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((2640026031/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-136373437/3125000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((12379/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-17450950083/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-17153187491/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩]) ht12 (by rfl)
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
  exact ht21

def seeds : List Endpoint := [⟨189, false, (669643686151/1000000000000)⟩, ⟨158, false, (807212743319/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨139, false, (42838108253/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨349, false, (164719824181/200000000000)⟩, ⟨348, false, (337836724617/1000000000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨128, false, (52124015181/62500000000)⟩, ⟨125, false, (802711279/976562500)⟩, ⟨124, false, (10942849079/12500000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨59, false, (327955489099/500000000000)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨29, false, (30781787559/62500000000)⟩, ⟨28, false, (250151630121/500000000000)⟩, ⟨25, false, (20485666139/31250000000)⟩, ⟨24, false, (81993482393/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨349, true, (140974202341/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨249, true, (60449825131/200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (290521307483/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (669643686151/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((669643686151/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (807212743319/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((807212743319/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (14618945673/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((14618945673/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (137014443127/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((137014443127/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (42838108253/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((42838108253/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (872637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((872637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (164719824181/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((164719824181/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (337836724617/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((337836724617/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (174822144359/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((174822144359/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (54767/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((54767/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52124015181/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52124015181/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (802711279/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((802711279/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (10942849079/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((10942849079/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (653525703033/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((653525703033/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (213270096/244140625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((213270096/244140625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (327955489099/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((327955489099/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (163978091307/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((163978091307/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (187911/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((187911/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (264393385033/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((264393385033/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (102635439289/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((102635439289/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (30781787559/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((30781787559/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (250151630121/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((250151630121/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (20485666139/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((20485666139/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (81993482393/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((81993482393/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (25177855641/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-25177855641/200000000000))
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
    floor_seed hs (3,5,1) true (537293/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-537293/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (140974202341/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-140974202341/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (127363/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-127363/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (60449825131/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-60449825131/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (537293/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-537293/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5603844637/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5603844637/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (290521307483/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-290521307483/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (22364560711/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-22364560711/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (537293/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-537293/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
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
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(-1,[26, 369]), (1,[36, 269]), (-1,[69, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,1,7⟩
def clause : Clause := [[(-1,[38, 178]), (-1,[18, 378]), (1,[78, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [[(-1,[346, 78]), (1,[467, 38]), (-1,[367, 48]), (-1,[347, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 9 0 2 6 8
def clause : Clause := [[(-1,[26, 489]), (-1,[268, 49]), (-1,[68, 249]), (1,[28, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (1,[126, 468]), (-1,[268, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(1,[134, 478]), (-1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.1
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 71, 58], ⟨26, false, (4911/15625)⟩⟩, ⟨.polynomial 1, [20, 72, 48], ⟨36, false, (342787/1000000)⟩⟩, ⟨.polynomial 2, [92, 80, 91, 87, 25], ⟨13, true, (23161/200000)⟩⟩, ⟨.polynomial 3, [92, 79, 89, 81, 26], ⟨18, true, (79979/500000)⟩⟩, ⟨.polynomial 4, [93, 66, 90, 68, 15], ⟨24, true, (210857/1000000)⟩⟩, ⟨.polynomial 5, [95, 61, 2, 73, 25], ⟨123, true, (23591/200000)⟩⟩, ⟨.polynomial 6, [91, 59, 89, 63, 26], ⟨358, true, (104133/1000000)⟩⟩, ⟨.polynomial 7, [75, 56, 1, 59, 16], ⟨239, true, (63549/500000)⟩⟩]
def state0 : List Endpoint := [⟨239, true, (63549/500000)⟩, ⟨358, true, (104133/1000000)⟩, ⟨123, true, (23591/200000)⟩, ⟨24, true, (210857/1000000)⟩, ⟨18, true, (79979/500000)⟩, ⟨13, true, (23161/200000)⟩, ⟨36, false, (342787/1000000)⟩, ⟨26, false, (4911/15625)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 54, 63, 57, 15], ⟨136, true, (10987/100000)⟩⟩, ⟨.polynomial 9, [4, 46, 89, 71, 22], ⟨48, true, (78059/500000)⟩⟩, ⟨.polynomial 10, [74, 37, 69, 48, 12], ⟨127, true, (51929/500000)⟩⟩, ⟨.polynomial 11, [67, 44, 60, 53, 17], ⟨149, true, (114211/1000000)⟩⟩, ⟨.polynomial 12, [68, 39, 62, 50, 14], ⟨137, true, (30949/250000)⟩⟩, ⟨.polynomial 13, [101, 59, 83, 80, 11], ⟨269, true, (4037/40000)⟩⟩, ⟨.polynomial 14, [85, 0, 84, 72, 13], ⟨689, true, (3513/31250)⟩⟩, ⟨.polynomial 15, [91, 73, 86, 75, 37], ⟨568, true, (52933/500000)⟩⟩]
def state1 : List Endpoint := [⟨568, true, (52933/500000)⟩, ⟨689, true, (3513/31250)⟩, ⟨269, true, (4037/40000)⟩, ⟨137, true, (30949/250000)⟩, ⟨149, true, (114211/1000000)⟩, ⟨127, true, (51929/500000)⟩, ⟨48, true, (78059/500000)⟩, ⟨136, true, (10987/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [99, 43, 12, 61, 21], ⟨78, true, (102283/1000000)⟩⟩, ⟨.polynomial 17, [73, 88, 54, 101, 70, 91, 22], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 18, [86, 91, 74, 105, 12, 97, 31], ⟨37, true, (14487/125000)⟩⟩, ⟨.polynomial 19, [74, 2, 67, 9, 73, 90, 38], ⟨467, true, (18903/200000)⟩⟩, ⟨.polynomial 20, [77, 108, 101, 87, 105, 83, 40], ⟨256, true, (95547/1000000)⟩⟩, ⟨.polynomial 21, [102, 8, 62, 18, 98, 77, 27], ⟨47, true, (22337/200000)⟩⟩, ⟨.polynomial 22, [103, 71, 61, 19, 97, 78, 28], ⟨49, true, (291431/1000000)⟩⟩, ⟨.polynomial 23, [81, 105, 94, 15, 109, 69, 26], ⟨26, true, (93003/1000000)⟩⟩]
def state2 : List Endpoint := [⟨26, true, (93003/1000000)⟩, ⟨49, true, (291431/1000000)⟩, ⟨47, true, (22337/200000)⟩, ⟨256, true, (95547/1000000)⟩, ⟨467, true, (18903/200000)⟩, ⟨37, true, (14487/125000)⟩, ⟨46, true, (71839/500000)⟩, ⟨78, true, (102283/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 67, 51, 76, 61, 68, 28], ⟨478, true, (7123/62500)⟩⟩, ⟨.polynomial 25, [110, 63, 102, 81, 6, 67, 43], ⟨357, true, (171757/1000000)⟩⟩, ⟨.polynomial 26, [0, 63, 71, 68, 19, 64, 35], ⟨578, true, (53041/500000)⟩⟩, ⟨.polynomial 27, [72, 15, 70, 65, 71, 64, 36], ⟨789, true, (95821/1000000)⟩⟩, ⟨.polynomial 28, [4, 63, 86, 5, 99, 89, 50], ⟨469, true, (25529/200000)⟩⟩, ⟨.polynomial 29, [24, 63, 93, 106, 118, 70, 47], ⟨257, true, (52037/500000)⟩⟩, ⟨.polynomial 30, [115, 59, 108, 78, 27, 62, 36], ⟨67, true, (12417/125000)⟩⟩, ⟨.polynomial 31, [95, 102, 111, 89, 120, 67, 55], ⟨168, true, (128919/1000000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (128919/1000000)⟩, ⟨67, true, (12417/125000)⟩, ⟨257, true, (52037/500000)⟩, ⟨469, true, (25529/200000)⟩, ⟨789, true, (95821/1000000)⟩, ⟨578, true, (53041/500000)⟩, ⟨357, true, (171757/1000000)⟩, ⟨478, true, (7123/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨168, true, (128919/1000000)⟩, ⟨67, true, (12417/125000)⟩, ⟨257, true, (52037/500000)⟩, ⟨469, true, (25529/200000)⟩, ⟨789, true, (95821/1000000)⟩, ⟨578, true, (53041/500000)⟩, ⟨478, true, (7123/62500)⟩, ⟨26, true, (93003/1000000)⟩, ⟨47, true, (22337/200000)⟩, ⟨256, true, (95547/1000000)⟩, ⟨467, true, (18903/200000)⟩, ⟨46, true, (71839/500000)⟩, ⟨568, true, (52933/500000)⟩, ⟨689, true, (3513/31250)⟩, ⟨137, true, (30949/250000)⟩, ⟨149, true, (114211/1000000)⟩, ⟨127, true, (51929/500000)⟩, ⟨136, true, (10987/100000)⟩, ⟨123, true, (23591/200000)⟩, ⟨24, true, (210857/1000000)⟩, ⟨13, true, (23161/200000)⟩, ⟨26, false, (4911/15625)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨158, false, (807212743319/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨348, false, (337836724617/1000000000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨128, false, (52124015181/62500000000)⟩, ⟨125, false, (802711279/976562500)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨59, false, (327955489099/500000000000)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨29, false, (30781787559/62500000000)⟩, ⟨28, false, (250151630121/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (60449825131/200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (290521307483/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 16, 17, 19, 20, 21, 23, 26, 27, 29, 31, 32, 33, 34, 35, 37, 38, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 57, 58, 59, 60, 62, 63, 65, 66, 68, 70, 71, 72, 74, 76, 77, 78, 79, 80, 83, 85, 87, 88, 89, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 113, 115, 116, 117, 121, 122] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [73, 45, 69, 57, 18, 3, 29], ⟨269, true, (163441/1000000)⟩⟩, ⟨.polynomial 33, [86, 45, 82, 57, 21, 6, 28], ⟨78, true, (160541/1000000)⟩⟩, ⟨.polynomial 34, [66, 45, 56, 57, 65, 49, 29], ⟨479, true, (12619/125000)⟩⟩, ⟨.polynomial 35, [10, 78, 68], ⟨28, true, (279003/1000000)⟩⟩, ⟨.polynomial 36, [12, 81, 55], ⟨14, true, (59537/200000)⟩⟩, ⟨.polynomial 37, [13, 79, 2], ⟨49, true, (305637/1000000)⟩⟩, ⟨.polynomial 38, [7, 80, 48], ⟨69, true, (35667/125000)⟩⟩, ⟨.polynomial 39, [5, 81, 11], ⟨89, true, (174681/500000)⟩⟩]
def state4 : List Endpoint := [⟨89, true, (174681/500000)⟩, ⟨69, true, (35667/125000)⟩, ⟨49, true, (305637/1000000)⟩, ⟨14, true, (59537/200000)⟩, ⟨28, true, (279003/1000000)⟩, ⟨479, true, (12619/125000)⟩, ⟨78, true, (160541/1000000)⟩, ⟨269, true, (163441/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [17, 73, 20], ⟨258, true, (294413/1000000)⟩⟩, ⟨.polynomial 41, [74, 8, 22], ⟨289, true, (368857/1000000)⟩⟩, ⟨.polynomial 42, [39, 24, 61], ⟨347, false, (131463/200000)⟩⟩, ⟨.polynomial 43, [73, 70, 21], ⟨347, true, (56103/200000)⟩⟩, ⟨.polynomial 44, [29, 70, 12], ⟨138, true, (331789/1000000)⟩⟩, ⟨.polynomial 45, [64, 19, 57], ⟨148, true, (4687/15625)⟩⟩, ⟨.polynomial 46, [0, 36], ⟨489, true, (25903/250000)⟩⟩, ⟨.polynomial 47, [88], ⟨123, true, (279/1000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨489, true, (25903/250000)⟩, ⟨148, true, (4687/15625)⟩, ⟨138, true, (331789/1000000)⟩, ⟨347, true, (56103/200000)⟩, ⟨347, false, (131463/200000)⟩, ⟨289, true, (368857/1000000)⟩, ⟨258, true, (294413/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [97], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 49, [80], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [59, 83, 93, 25, 58, 52], ⟨69, false, (640341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [60, 84, 94, 26, 105, 50], ⟨126, false, (506643/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 3,1, false⟩, [61, 85, 95, 27, 3, 4, 46], ⟨136, false, (329751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 86, 96, 28, 103, 91, 74], ⟨456, true, (125017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [63, 87, 97, 29, 16, 88, 7], ⟨469, true, (178089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [64, 88, 98, 30, 102, 14], ⟨568, true, (108731/1000000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (108731/1000000)⟩, ⟨469, true, (178089/1000000)⟩, ⟨456, true, (125017/1000000)⟩, ⟨136, false, (329751/1000000)⟩, ⟨126, false, (506643/1000000)⟩, ⟨69, false, (640341/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [65, 89, 99, 31, 16, 14], ⟨689, true, (133507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [63, 83, 100, 109, 20, 88, 11], ⟨146, true, (91947/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 84, 101, 110, 103, 40, 70], ⟨167, true, (6151/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [64, 78, 104, 35, 105, 79, 75], ⟨579, true, (116013/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 77, 105, 108, 39, 6, 2], ⟨467, true, (40521/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [64, 1, 103, 109, 104, 5, 4], ⟨678, true, (100973/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 72, 104, 31, 112, 8, 82], ⟨457, true, (6883/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 73, 105, 32, 110, 7, 77], ⟨578, true, (123971/1000000)⟩⟩]
def state7 : List Endpoint := [⟨578, true, (123971/1000000)⟩, ⟨457, true, (6883/62500)⟩, ⟨678, true, (100973/1000000)⟩, ⟨467, true, (40521/250000)⟩, ⟨579, true, (116013/1000000)⟩, ⟨167, true, (6151/62500)⟩, ⟨146, true, (91947/250000)⟩, ⟨689, true, (133507/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [64, 81, 48, 34, 99, 85, 18], ⟨478, true, (140249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [62, 84, 47, 21, 120, 52, 119], ⟨27, true, (109691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [63, 85, 48, 22, 62, 60], ⟨378, false, (283357/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [24, 6, 94, 97, 18, 30, 112], ⟨16, true, (10489/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [25, 7, 95, 98, 99, 50], ⟨136, true, (23141/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [2, 7, 95, 96, 124, 3, 33], ⟨26, true, (63131/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [62, 82, 5, 89, 57, 124, 34], ⟨27, true, (6583/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [63, 83, 6, 90, 68, 100], ⟨347, false, (639849/1000000)⟩⟩]
def state8 : List Endpoint := [⟨347, false, (639849/1000000)⟩, ⟨27, true, (6583/50000)⟩, ⟨26, true, (63131/500000)⟩, ⟨136, true, (23141/200000)⟩, ⟨16, true, (10489/62500)⟩, ⟨378, false, (283357/500000)⟩, ⟨27, true, (109691/1000000)⟩, ⟨478, true, (140249/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨347, false, (639849/1000000)⟩, ⟨27, true, (6583/50000)⟩, ⟨26, true, (63131/500000)⟩, ⟨136, true, (23141/200000)⟩, ⟨16, true, (10489/62500)⟩, ⟨478, true, (140249/1000000)⟩, ⟨578, true, (123971/1000000)⟩, ⟨457, true, (6883/62500)⟩, ⟨678, true, (100973/1000000)⟩, ⟨467, true, (40521/250000)⟩, ⟨579, true, (116013/1000000)⟩, ⟨167, true, (6151/62500)⟩, ⟨146, true, (91947/250000)⟩, ⟨689, true, (133507/1000000)⟩, ⟨568, true, (108731/1000000)⟩, ⟨469, true, (178089/1000000)⟩, ⟨456, true, (125017/1000000)⟩, ⟨136, false, (329751/1000000)⟩, ⟨126, false, (506643/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, true, (331789/1000000)⟩, ⟨69, true, (35667/125000)⟩, ⟨14, true, (59537/200000)⟩, ⟨269, true, (163441/1000000)⟩, ⟨168, true, (128919/1000000)⟩, ⟨789, true, (95821/1000000)⟩, ⟨256, true, (95547/1000000)⟩, ⟨149, true, (114211/1000000)⟩, ⟨26, false, (4911/15625)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨158, false, (807212743319/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨128, false, (52124015181/62500000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨59, false, (327955489099/500000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨28, false, (250151630121/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (290521307483/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 33, 35, 39, 40, 44, 49, 55, 61, 62, 63, 64, 65, 67, 69, 70, 71, 73, 75, 77, 78, 79, 81, 82, 83, 84, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [33, 47, 5, 51, 62, 22], ⟨137, true, (130513/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [33, 48, 7, 50, 82, 21, 81], ⟨37, true, (154379/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [33, 29, 48, 49, 6, 75, 25], ⟨67, true, (65209/500000)⟩⟩, ⟨.polynomial 0, [5, 76, 67], ⟨28, true, (156131/500000)⟩⟩, ⟨.polynomial 50, [2, 76, 59], ⟨39, true, (247379/500000)⟩⟩, ⟨.polynomial 51, [82, 77, 15], ⟨59, true, (302013/1000000)⟩⟩, ⟨.polynomial 52, [3, 78, 51], ⟨69, true, (158209/500000)⟩⟩, ⟨.polynomial 53, [35, 71, 21], ⟨258, true, (148639/500000)⟩⟩]
def state9 : List Endpoint := [⟨258, true, (148639/500000)⟩, ⟨69, true, (158209/500000)⟩, ⟨59, true, (302013/1000000)⟩, ⟨39, true, (247379/500000)⟩, ⟨28, true, (156131/500000)⟩, ⟨67, true, (65209/500000)⟩, ⟨37, true, (154379/500000)⟩, ⟨137, true, (130513/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [69, 66, 17], ⟨347, true, (87021/250000)⟩⟩, ⟨.polynomial 55, [70, 65, 24], ⟨349, true, (364089/1000000)⟩⟩, ⟨.polynomial 56, [13, 67, 36], ⟨138, true, (42203/125000)⟩⟩, ⟨.polynomial 57, [10, 66, 57], ⟨139, true, (316513/1000000)⟩⟩, ⟨.polynomial 58, [70, 69, 20], ⟨378, true, (286973/1000000)⟩⟩, ⟨.polynomial 59, [70, 69, 26], ⟨389, true, (319507/1000000)⟩⟩, ⟨.polynomial 60, [65, 19, 61], ⟨148, true, (326249/1000000)⟩⟩, ⟨.polynomial 61, [26, 61, 60], ⟨169, true, (4444/15625)⟩⟩]
def state10 : List Endpoint := [⟨169, true, (4444/15625)⟩, ⟨148, true, (326249/1000000)⟩, ⟨389, true, (319507/1000000)⟩, ⟨378, true, (286973/1000000)⟩, ⟨139, true, (316513/1000000)⟩, ⟨138, true, (42203/125000)⟩, ⟨349, true, (364089/1000000)⟩, ⟨347, true, (87021/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [98, 81, 12, 83, 54], ⟨24, true, (116143/500000)⟩⟩, ⟨.polynomial 7, [88, 5, 38, 7, 53], ⟨239, true, (43447/200000)⟩⟩, ⟨.polynomial 62, [81, 7, 78, 77, 54], ⟨358, true, (53179/500000)⟩⟩, ⟨.polynomial 63, [81, 77, 80, 18, 19], ⟨136, true, (749/6250)⟩⟩, ⟨.polynomial 64, [73, 49, 72, 5, 39], ⟨489, true, (26773/200000)⟩⟩, ⟨.polynomial 11, [83, 69, 9, 75, 56], ⟨149, true, (119623/1000000)⟩⟩, ⟨.polynomial 12, [84, 69, 11, 73, 55], ⟨137, true, (26251/200000)⟩⟩, ⟨.polynomial 14, [96, 48, 16, 87, 53], ⟨689, true, (70993/500000)⟩⟩]
def state11 : List Endpoint := [⟨689, true, (70993/500000)⟩, ⟨137, true, (26251/200000)⟩, ⟨149, true, (119623/1000000)⟩, ⟨489, true, (26773/200000)⟩, ⟨136, true, (749/6250)⟩, ⟨358, true, (53179/500000)⟩, ⟨239, true, (43447/200000)⟩, ⟨24, true, (116143/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [85, 8, 80, 36, 41], ⟨469, true, (183941/1000000)⟩⟩, ⟨.polynomial 15, [101, 89, 98, 17, 69], ⟨568, true, (6829/62500)⟩⟩, ⟨.polynomial 66, [11, 107, 15, 105, 86, 104, 62], ⟨58, true, (149663/500000)⟩⟩, ⟨.polynomial 67, [83, 23, 20, 96, 22, 91, 64], ⟨36, true, (1863/15625)⟩⟩, ⟨.polynomial 21, [107, 5, 35, 48, 105, 90, 63], ⟨47, true, (136083/1000000)⟩⟩, ⟨.polynomial 68, [97, 9, 45, 50, 95, 88, 65], ⟨256, true, (30413/250000)⟩⟩, ⟨.polynomial 69, [81, 87, 77, 91, 15, 88, 47], ⟨478, true, (14447/100000)⟩⟩, ⟨.polynomial 23, [95, 26, 104, 13, 27, 87, 65], ⟨26, true, (34761/250000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (34761/250000)⟩, ⟨478, true, (14447/100000)⟩, ⟨256, true, (30413/250000)⟩, ⟨47, true, (136083/1000000)⟩, ⟨36, true, (1863/15625)⟩, ⟨58, true, (149663/500000)⟩, ⟨568, true, (6829/62500)⟩, ⟨469, true, (183941/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨26, true, (34761/250000)⟩, ⟨478, true, (14447/100000)⟩, ⟨256, true, (30413/250000)⟩, ⟨47, true, (136083/1000000)⟩, ⟨36, true, (1863/15625)⟩, ⟨58, true, (149663/500000)⟩, ⟨568, true, (6829/62500)⟩, ⟨469, true, (183941/1000000)⟩, ⟨689, true, (70993/500000)⟩, ⟨137, true, (26251/200000)⟩, ⟨149, true, (119623/1000000)⟩, ⟨489, true, (26773/200000)⟩, ⟨136, true, (749/6250)⟩, ⟨358, true, (53179/500000)⟩, ⟨24, true, (116143/500000)⟩, ⟨169, true, (4444/15625)⟩, ⟨148, true, (326249/1000000)⟩, ⟨389, true, (319507/1000000)⟩, ⟨378, true, (286973/1000000)⟩, ⟨347, true, (87021/250000)⟩, ⟨59, true, (302013/1000000)⟩, ⟨39, true, (247379/500000)⟩, ⟨37, true, (154379/500000)⟩, ⟨347, false, (639849/1000000)⟩, ⟨27, true, (6583/50000)⟩, ⟨457, true, (6883/62500)⟩, ⟨579, true, (116013/1000000)⟩, ⟨456, true, (125017/1000000)⟩, ⟨126, false, (506643/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨14, true, (59537/200000)⟩, ⟨26, false, (4911/15625)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨128, false, (52124015181/62500000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨59, false, (327955489099/500000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨28, false, (250151630121/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 26, 27, 30, 32, 33, 39, 42, 48, 50, 51, 52, 53, 56, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 113, 114] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [81, 53, 78, 64, 22, 56, 43], ⟨357, true, (102029/500000)⟩⟩, ⟨.polynomial 26, [0, 17, 19, 57, 14, 54, 39], ⟨578, true, (128807/1000000)⟩⟩, ⟨.polynomial 27, [20, 12, 19, 55, 59, 18, 40], ⟨789, true, (107977/1000000)⟩⟩, ⟨.polynomial 70, [67, 78, 35, 62, 33, 55, 48], ⟨168, true, (35981/250000)⟩⟩, ⟨.polynomial 32, [77, 19, 73, 62, 35, 11, 42], ⟨269, true, (41331/200000)⟩⟩, ⟨.polynomial 33, [86, 54, 84, 23, 35, 3, 42], ⟨78, true, (95097/500000)⟩⟩, ⟨.polynomial 34, [71, 54, 62, 63, 70, 32, 43], ⟨479, true, (59627/500000)⟩⟩, ⟨.polynomial 35, [7, 82, 73], ⟨28, true, (81261/250000)⟩⟩]
def state13 : List Endpoint := [⟨28, true, (81261/250000)⟩, ⟨479, true, (59627/500000)⟩, ⟨78, true, (95097/500000)⟩, ⟨269, true, (41331/200000)⟩, ⟨168, true, (35981/250000)⟩, ⟨789, true, (107977/1000000)⟩, ⟨578, true, (128807/1000000)⟩, ⟨357, true, (102029/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [12, 83, 67], ⟨38, true, (19077/62500)⟩⟩, ⟨.polynomial 36, [12, 86, 62], ⟨14, true, (322083/1000000)⟩⟩, ⟨.polynomial 37, [13, 84, 3], ⟨49, true, (348337/1000000)⟩⟩, ⟨.polynomial 39, [5, 85, 8], ⟨89, true, (391171/1000000)⟩⟩, ⟨.polynomial 40, [14, 78, 18], ⟨258, true, (80979/250000)⟩⟩, ⟨.polynomial 41, [79, 8, 21], ⟨289, true, (441641/1000000)⟩⟩, ⟨.polynomial 72, [77, 72, 21], ⟨349, true, (369941/1000000)⟩⟩, ⟨.polynomial 44, [27, 74, 11], ⟨138, true, (89191/250000)⟩⟩]
def state14 : List Endpoint := [⟨138, true, (89191/250000)⟩, ⟨349, true, (369941/1000000)⟩, ⟨289, true, (441641/1000000)⟩, ⟨258, true, (80979/250000)⟩, ⟨89, true, (391171/1000000)⟩, ⟨49, true, (348337/1000000)⟩, ⟨14, true, (322083/1000000)⟩, ⟨38, true, (19077/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 45, [69, 17, 65], ⟨148, true, (33047/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [63, 83, 92, 17, 22, 4], ⟨568, true, (28963/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [64, 84, 93, 18, 6, 4], ⟨689, true, (154809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [63, 78, 94, 23, 9, 83, 2], ⟨146, true, (48673/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [64, 79, 95, 24, 23, 39, 21], ⟨467, true, (175259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [65, 80, 96, 25, 10, 6, 32], ⟨469, true, (13319/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [66, 81, 97, 26, 99, 31, 71], ⟨167, true, (6233/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 76, 100, 26, 43, 77, 73], ⟨579, true, (5943/50000)⟩⟩]
def state15 : List Endpoint := [⟨579, true, (5943/50000)⟩, ⟨167, true, (6233/62500)⟩, ⟨469, true, (13319/62500)⟩, ⟨467, true, (175259/1000000)⟩, ⟨146, true, (48673/125000)⟩, ⟨689, true, (154809/1000000)⟩, ⟨568, true, (28963/250000)⟩, ⟨148, true, (33047/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [66, 0, 98, 102, 99, 6, 5], ⟨678, true, (105003/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 88, 93, 97, 49, 47, 28], ⟨67, true, (157491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [49, 5, 86, 89, 90, 35], ⟨136, true, (29987/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [64, 78, 36, 26, 89, 82, 10], ⟨478, true, (14853/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [63, 77, 0, 81, 42, 110, 20], ⟨27, true, (28049/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [64, 78, 1, 82, 93, 13], ⟨137, true, (13369/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [64, 27, 78, 79, 60, 21, 51], ⟨37, true, (312607/1000000)⟩⟩, ⟨.polynomial 50, [0, 105, 88], ⟨39, true, (498607/1000000)⟩⟩]
def state16 : List Endpoint := [⟨39, true, (498607/1000000)⟩, ⟨37, true, (312607/1000000)⟩, ⟨137, true, (13369/100000)⟩, ⟨27, true, (28049/200000)⟩, ⟨478, true, (14853/100000)⟩, ⟨136, true, (29987/250000)⟩, ⟨67, true, (157491/1000000)⟩, ⟨678, true, (105003/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨39, true, (498607/1000000)⟩, ⟨37, true, (312607/1000000)⟩, ⟨137, true, (13369/100000)⟩, ⟨27, true, (28049/200000)⟩, ⟨478, true, (14853/100000)⟩, ⟨136, true, (29987/250000)⟩, ⟨67, true, (157491/1000000)⟩, ⟨678, true, (105003/1000000)⟩, ⟨579, true, (5943/50000)⟩, ⟨167, true, (6233/62500)⟩, ⟨469, true, (13319/62500)⟩, ⟨467, true, (175259/1000000)⟩, ⟨146, true, (48673/125000)⟩, ⟨689, true, (154809/1000000)⟩, ⟨568, true, (28963/250000)⟩, ⟨14, true, (322083/1000000)⟩, ⟨28, true, (81261/250000)⟩, ⟨269, true, (41331/200000)⟩, ⟨168, true, (35981/250000)⟩, ⟨256, true, (30413/250000)⟩, ⟨58, true, (149663/500000)⟩, ⟨149, true, (119623/1000000)⟩, ⟨347, false, (639849/1000000)⟩, ⟨457, true, (6883/62500)⟩, ⟨456, true, (125017/1000000)⟩, ⟨126, false, (506643/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (4911/15625)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨128, false, (52124015181/62500000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨59, false, (327955489099/500000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨28, false, (250151630121/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22, 24, 27, 28, 34, 37, 42, 55, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [73, 69, 8], ⟨59, true, (15243/50000)⟩⟩, ⟨.polynomial 52, [7, 70, 44], ⟨69, true, (343491/1000000)⟩⟩, ⟨.polynomial 53, [21, 63, 16], ⟨258, true, (41313/125000)⟩⟩, ⟨.polynomial 54, [61, 58, 14], ⟨347, true, (361259/1000000)⟩⟩, ⟨.polynomial 55, [62, 57, 14], ⟨349, true, (6236/15625)⟩⟩, ⟨.polynomial 56, [10, 59, 23], ⟨138, true, (44609/125000)⟩⟩, ⟨.polynomial 57, [8, 58, 50], ⟨139, true, (31969/100000)⟩⟩, ⟨.polynomial 58, [62, 61, 14], ⟨378, true, (291003/1000000)⟩⟩]
def state17 : List Endpoint := [⟨378, true, (291003/1000000)⟩, ⟨139, true, (31969/100000)⟩, ⟨138, true, (44609/125000)⟩, ⟨349, true, (6236/15625)⟩, ⟨347, true, (361259/1000000)⟩, ⟨258, true, (41313/125000)⟩, ⟨69, true, (343491/1000000)⟩, ⟨59, true, (15243/50000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 59, [62, 61, 21], ⟨389, true, (340809/1000000)⟩⟩, ⟨.polynomial 60, [57, 13, 54], ⟨148, true, (33453/100000)⟩⟩, ⟨.polynomial 61, [19, 54, 53], ⟨169, true, (8929/31250)⟩⟩, ⟨.polynomial 4, [88, 73, 27, 75, 47], ⟨24, true, (240521/1000000)⟩⟩, ⟨.polynomial 7, [80, 5, 40, 7, 46], ⟨239, true, (9177/40000)⟩⟩, ⟨.polynomial 63, [72, 68, 71, 15, 35], ⟨136, true, (60151/500000)⟩⟩, ⟨.polynomial 64, [64, 35, 63, 4, 40], ⟨489, true, (69013/500000)⟩⟩, ⟨.polynomial 11, [74, 61, 8, 66, 48], ⟨149, true, (120081/1000000)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (120081/1000000)⟩, ⟨489, true, (69013/500000)⟩, ⟨136, true, (60151/500000)⟩, ⟨239, true, (9177/40000)⟩, ⟨24, true, (240521/1000000)⟩, ⟨169, true, (8929/31250)⟩, ⟨148, true, (33453/100000)⟩, ⟨389, true, (340809/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 12, [75, 61, 10, 64, 47], ⟨137, true, (16713/125000)⟩⟩, ⟨.polynomial 14, [87, 34, 15, 78, 46], ⟨689, true, (162783/1000000)⟩⟩, ⟨.polynomial 73, [81, 36, 79, 30, 43], ⟨468, true, (48947/500000)⟩⟩, ⟨.polynomial 15, [39, 80, 89, 16, 61], ⟨568, true, (117077/1000000)⟩⟩, ⟨.polynomial 66, [10, 96, 14, 95, 77, 94, 54], ⟨58, true, (77089/250000)⟩⟩, ⟨.polynomial 67, [74, 37, 19, 87, 21, 82, 56], ⟨36, true, (12387/100000)⟩⟩, ⟨.polynomial 21, [97, 5, 45, 49, 95, 81, 55], ⟨47, true, (27317/200000)⟩⟩, ⟨.polynomial 68, [88, 9, 47, 51, 86, 79, 57], ⟨256, true, (121747/1000000)⟩⟩]
def state19 : List Endpoint := [⟨256, true, (121747/1000000)⟩, ⟨47, true, (27317/200000)⟩, ⟨36, true, (12387/100000)⟩, ⟨58, true, (77089/250000)⟩, ⟨568, true, (117077/1000000)⟩, ⟨468, true, (48947/500000)⟩, ⟨689, true, (162783/1000000)⟩, ⟨137, true, (16713/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [85, 24, 94, 11, 40, 77, 56], ⟨26, true, (142957/1000000)⟩⟩, ⟨.polynomial 25, [101, 73, 98, 84, 26, 76, 64], ⟨357, true, (204703/1000000)⟩⟩, ⟨.polynomial 27, [18, 10, 17, 74, 78, 16, 60], ⟨789, true, (27957/250000)⟩⟩, ⟨.polynomial 70, [86, 97, 42, 81, 54, 8, 68], ⟨168, true, (2967/20000)⟩⟩, ⟨.polynomial 32, [96, 17, 92, 81, 56, 38, 62], ⟨269, true, (108191/500000)⟩⟩, ⟨.polynomial 34, [89, 73, 80, 81, 88, 37, 62], ⟨479, true, (60759/500000)⟩⟩, ⟨.polynomial 35, [5, 100, 91], ⟨28, true, (328957/1000000)⟩⟩, ⟨.polynomial 71, [9, 101, 85], ⟨38, true, (30987/100000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (30987/100000)⟩, ⟨28, true, (328957/1000000)⟩, ⟨479, true, (60759/500000)⟩, ⟨269, true, (108191/500000)⟩, ⟨168, true, (2967/20000)⟩, ⟨789, true, (27957/250000)⟩, ⟨357, true, (204703/1000000)⟩, ⟨26, true, (142957/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [9, 104, 80], ⟨14, true, (64517/200000)⟩⟩, ⟨.polynomial 37, [10, 102, 3], ⟨49, true, (351103/1000000)⟩⟩, ⟨.polynomial 74, [97, 95, 15], ⟨248, true, (141947/500000)⟩⟩, ⟨.polynomial 40, [11, 96, 15], ⟨258, true, (20739/62500)⟩⟩, ⟨.polynomial 44, [22, 90, 8], ⟨138, true, (90413/250000)⟩⟩, ⟨.polynomial 75, [91, 90, 19], ⟨389, true, (348783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [80, 99, 108, 13, 17, 2], ⟨568, true, (119001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [79, 93, 109, 17, 6, 98, 29], ⟨146, true, (78141/200000)⟩⟩]
def state21 : List Endpoint := [⟨146, true, (78141/200000)⟩, ⟨568, true, (119001/1000000)⟩, ⟨389, true, (348783/1000000)⟩, ⟨138, true, (90413/250000)⟩, ⟨258, true, (20739/62500)⟩, ⟨248, true, (141947/500000)⟩, ⟨49, true, (351103/1000000)⟩, ⟨14, true, (64517/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨146, true, (78141/200000)⟩, ⟨568, true, (119001/1000000)⟩, ⟨389, true, (348783/1000000)⟩, ⟨138, true, (90413/250000)⟩, ⟨248, true, (141947/500000)⟩, ⟨49, true, (351103/1000000)⟩, ⟨14, true, (64517/200000)⟩, ⟨38, true, (30987/100000)⟩, ⟨28, true, (328957/1000000)⟩, ⟨269, true, (108191/500000)⟩, ⟨168, true, (2967/20000)⟩, ⟨789, true, (27957/250000)⟩, ⟨357, true, (204703/1000000)⟩, ⟨256, true, (121747/1000000)⟩, ⟨47, true, (27317/200000)⟩, ⟨36, true, (12387/100000)⟩, ⟨58, true, (77089/250000)⟩, ⟨689, true, (162783/1000000)⟩, ⟨137, true, (16713/125000)⟩, ⟨149, true, (120081/1000000)⟩, ⟨489, true, (69013/500000)⟩, ⟨24, true, (240521/1000000)⟩, ⟨148, true, (33453/100000)⟩, ⟨349, true, (6236/15625)⟩, ⟨347, true, (361259/1000000)⟩, ⟨59, true, (15243/50000)⟩, ⟨39, true, (498607/1000000)⟩, ⟨37, true, (312607/1000000)⟩, ⟨27, true, (28049/200000)⟩, ⟨478, true, (14853/100000)⟩, ⟨347, false, (639849/1000000)⟩, ⟨457, true, (6883/62500)⟩, ⟨456, true, (125017/1000000)⟩, ⟨126, false, (506643/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (4911/15625)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨128, false, (52124015181/62500000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨59, false, (327955489099/500000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨28, false, (250151630121/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 24, 25, 28, 30, 35, 36, 39, 40, 41, 43, 44, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [48, 62, 77, 15, 14, 24, 29], ⟨467, true, (178897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [49, 63, 78, 16, 6, 24, 21], ⟨469, true, (221417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [50, 64, 79, 17, 81, 20, 55], ⟨167, true, (50079/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [50, 59, 82, 17, 28, 60, 57], ⟨579, true, (119213/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [50, 0, 80, 84, 81, 5, 21], ⟨678, true, (5329/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 71, 75, 79, 33, 32, 19], ⟨67, true, (81077/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [36, 5, 69, 72, 73, 24], ⟨136, true, (7519/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [48, 62, 25, 19, 72, 65, 29], ⟨478, true, (74829/500000)⟩⟩]
def state22 : List Endpoint := [⟨478, true, (74829/500000)⟩, ⟨136, true, (7519/62500)⟩, ⟨67, true, (81077/500000)⟩, ⟨678, true, (5329/50000)⟩, ⟨579, true, (119213/1000000)⟩, ⟨167, true, (50079/500000)⟩, ⟨469, true, (221417/1000000)⟩, ⟨467, true, (178897/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [47, 61, 0, 64, 29, 92, 16], ⟨27, true, (14179/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [48, 62, 1, 65, 76, 12], ⟨137, true, (16789/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [48, 21, 62, 63, 45, 17, 36], ⟨37, true, (156893/500000)⟩⟩, ⟨.polynomial 50, [0, 87, 71], ⟨39, true, (249893/500000)⟩⟩, ⟨.polynomial 51, [92, 88, 8], ⟨59, true, (305213/1000000)⟩⟩, ⟨.polynomial 52, [7, 89, 64], ⟨69, true, (174077/500000)⟩⟩, ⟨.polynomial 53, [27, 83, 15], ⟨258, true, (83437/250000)⟩⟩, ⟨.polynomial 54, [81, 78, 14], ⟨347, true, (364897/1000000)⟩⟩]
def state23 : List Endpoint := [⟨347, true, (364897/1000000)⟩, ⟨258, true, (83437/250000)⟩, ⟨69, true, (174077/500000)⟩, ⟨59, true, (305213/1000000)⟩, ⟨39, true, (249893/500000)⟩, ⟨37, true, (156893/500000)⟩, ⟨137, true, (16789/125000)⟩, ⟨27, true, (14179/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 55, [82, 77, 14], ⟨349, true, (407417/1000000)⟩⟩, ⟨.polynomial 56, [10, 79, 27], ⟨138, true, (180827/500000)⟩⟩, ⟨.polynomial 57, [8, 78, 70], ⟨139, true, (40039/125000)⟩⟩, ⟨.polynomial 58, [82, 81, 14], ⟨378, true, (14629/50000)⟩⟩, ⟨.polynomial 60, [76, 12, 73], ⟨148, true, (167829/500000)⟩⟩, ⟨.polynomial 61, [18, 73, 72], ⟨169, true, (143079/500000)⟩⟩, ⟨.polynomial 4, [106, 26, 30, 93, 66], ⟨24, true, (243587/1000000)⟩⟩, ⟨.polynomial 7, [98, 4, 59, 6, 65], ⟨239, true, (232277/1000000)⟩⟩]
def state24 : List Endpoint := [⟨239, true, (232277/1000000)⟩, ⟨24, true, (243587/1000000)⟩, ⟨169, true, (143079/500000)⟩, ⟨148, true, (167829/500000)⟩, ⟨378, true, (14629/50000)⟩, ⟨139, true, (40039/125000)⟩, ⟨138, true, (180827/500000)⟩, ⟨349, true, (407417/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 63, [91, 87, 90, 14, 54], ⟨136, true, (15049/125000)⟩⟩, ⟨.polynomial 76, [9, 4, 90, 81, 67], ⟨478, true, (75007/500000)⟩⟩, ⟨.polynomial 64, [84, 45, 83, 5, 60], ⟨489, true, (34627/250000)⟩⟩, ⟨.polynomial 11, [94, 81, 8, 86, 68], ⟨149, true, (120171/1000000)⟩⟩, ⟨.polynomial 12, [95, 81, 10, 84, 67], ⟨137, true, (134313/1000000)⟩⟩, ⟨.polynomial 14, [106, 38, 15, 98, 66], ⟨689, true, (167041/1000000)⟩⟩, ⟨.polynomial 73, [100, 40, 99, 30, 63], ⟨468, true, (98949/1000000)⟩⟩, ⟨.polynomial 15, [47, 100, 108, 16, 81], ⟨568, true, (59679/500000)⟩⟩]
def state25 : List Endpoint := [⟨568, true, (59679/500000)⟩, ⟨468, true, (98949/1000000)⟩, ⟨689, true, (167041/1000000)⟩, ⟨137, true, (134313/1000000)⟩, ⟨149, true, (120171/1000000)⟩, ⟨489, true, (34627/250000)⟩, ⟨478, true, (75007/500000)⟩, ⟨136, true, (15049/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨568, true, (59679/500000)⟩, ⟨468, true, (98949/1000000)⟩, ⟨689, true, (167041/1000000)⟩, ⟨137, true, (134313/1000000)⟩, ⟨149, true, (120171/1000000)⟩, ⟨489, true, (34627/250000)⟩, ⟨478, true, (75007/500000)⟩, ⟨136, true, (15049/125000)⟩, ⟨239, true, (232277/1000000)⟩, ⟨24, true, (243587/1000000)⟩, ⟨169, true, (143079/500000)⟩, ⟨148, true, (167829/500000)⟩, ⟨378, true, (14629/50000)⟩, ⟨138, true, (180827/500000)⟩, ⟨349, true, (407417/1000000)⟩, ⟨347, true, (364897/1000000)⟩, ⟨69, true, (174077/500000)⟩, ⟨59, true, (305213/1000000)⟩, ⟨39, true, (249893/500000)⟩, ⟨37, true, (156893/500000)⟩, ⟨27, true, (14179/100000)⟩, ⟨579, true, (119213/1000000)⟩, ⟨469, true, (221417/1000000)⟩, ⟨389, true, (348783/1000000)⟩, ⟨14, true, (64517/200000)⟩, ⟨28, true, (328957/1000000)⟩, ⟨347, false, (639849/1000000)⟩, ⟨457, true, (6883/62500)⟩, ⟨456, true, (125017/1000000)⟩, ⟨126, false, (506643/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (4911/15625)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨128, false, (52124015181/62500000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨59, false, (327955489099/500000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨28, false, (250151630121/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 23, 28, 30, 34, 38, 40, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [11, 78, 13, 77, 60, 76, 38], ⟨58, true, (77507/250000)⟩⟩, ⟨.polynomial 67, [57, 26, 17, 69, 19, 65, 40], ⟨36, true, (24981/200000)⟩⟩, ⟨.polynomial 21, [79, 5, 29, 33, 77, 64, 39], ⟨47, true, (13671/100000)⟩⟩, ⟨.polynomial 68, [70, 10, 31, 35, 68, 62, 41], ⟨256, true, (60883/500000)⟩⟩, ⟨.polynomial 23, [68, 22, 76, 12, 29, 60, 40], ⟨26, true, (28807/200000)⟩⟩, ⟨.polynomial 27, [17, 9, 28, 56, 60, 16, 43], ⟨789, true, (113043/1000000)⟩⟩, ⟨.polynomial 70, [68, 78, 30, 63, 37, 7, 51], ⟨168, true, (29753/200000)⟩⟩, ⟨.polynomial 32, [77, 17, 73, 63, 39, 29, 45], ⟨269, true, (219173/1000000)⟩⟩]
def state26 : List Endpoint := [⟨269, true, (219173/1000000)⟩, ⟨168, true, (29753/200000)⟩, ⟨789, true, (113043/1000000)⟩, ⟨26, true, (28807/200000)⟩, ⟨256, true, (60883/500000)⟩, ⟨47, true, (13671/100000)⟩, ⟨36, true, (24981/200000)⟩, ⟨58, true, (77507/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [71, 56, 62, 63, 70, 29, 45], ⟨479, true, (60899/500000)⟩⟩, ⟨.polynomial 35, [4, 81, 73], ⟨28, true, (66007/200000)⟩⟩, ⟨.polynomial 71, [8, 82, 67], ⟨38, true, (62181/200000)⟩⟩, ⟨.polynomial 36, [8, 85, 62], ⟨14, true, (32271/100000)⟩⟩, ⟨.polynomial 37, [9, 83, 3], ⟨49, true, (87877/250000)⟩⟩, ⟨.polynomial 74, [78, 77, 14], ⟨248, true, (284949/1000000)⟩⟩, ⟨.polynomial 40, [10, 78, 14], ⟨258, true, (83531/250000)⟩⟩, ⟨.polynomial 44, [22, 72, 8], ⟨138, true, (362157/1000000)⟩⟩]
def state27 : List Endpoint := [⟨138, true, (362157/1000000)⟩, ⟨258, true, (83531/250000)⟩, ⟨248, true, (284949/1000000)⟩, ⟨49, true, (87877/250000)⟩, ⟨14, true, (32271/100000)⟩, ⟨38, true, (62181/200000)⟩, ⟨28, true, (66007/200000)⟩, ⟨479, true, (60899/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 75, [73, 72, 18], ⟨389, true, (353041/1000000)⟩⟩, ⟨.polynomial 45, [68, 23, 66], ⟨148, true, (168007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [64, 82, 90, 13, 17, 3], ⟨568, true, (119739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [63, 76, 91, 17, 7, 81, 1], ⟨146, true, (24447/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [64, 77, 92, 18, 17, 35, 26], ⟨467, true, (11249/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [65, 78, 93, 19, 8, 35, 26], ⟨469, true, (223263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [66, 79, 94, 20, 96, 25, 71], ⟨167, true, (20053/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 74, 97, 20, 40, 75, 73], ⟨579, true, (14907/125000)⟩⟩]
def state28 : List Endpoint := [⟨579, true, (14907/125000)⟩, ⟨167, true, (20053/200000)⟩, ⟨469, true, (223263/1000000)⟩, ⟨467, true, (11249/62500)⟩, ⟨146, true, (24447/62500)⟩, ⟨568, true, (119739/1000000)⟩, ⟨148, true, (168007/500000)⟩, ⟨389, true, (353041/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [66, 0, 95, 99, 96, 5, 26], ⟨678, true, (107289/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 86, 90, 94, 45, 44, 22], ⟨67, true, (162631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [64, 77, 29, 41, 86, 8], ⟨478, true, (150163/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [62, 76, 0, 78, 36, 106, 17], ⟨27, true, (142317/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [63, 77, 1, 79, 90, 12], ⟨137, true, (134377/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [63, 23, 77, 78, 60, 18, 47], ⟨37, true, (314093/1000000)⟩⟩, ⟨.polynomial 50, [0, 101, 85], ⟨39, true, (500093/1000000)⟩⟩, ⟨.polynomial 51, [106, 102, 7], ⟨59, true, (38157/125000)⟩⟩]
def state29 : List Endpoint := [⟨59, true, (38157/125000)⟩, ⟨39, true, (500093/1000000)⟩, ⟨37, true, (314093/1000000)⟩, ⟨137, true, (134377/1000000)⟩, ⟨27, true, (142317/1000000)⟩, ⟨478, true, (150163/1000000)⟩, ⟨67, true, (162631/1000000)⟩, ⟨678, true, (107289/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨59, true, (38157/125000)⟩, ⟨39, true, (500093/1000000)⟩, ⟨37, true, (314093/1000000)⟩, ⟨137, true, (134377/1000000)⟩, ⟨27, true, (142317/1000000)⟩, ⟨478, true, (150163/1000000)⟩, ⟨67, true, (162631/1000000)⟩, ⟨678, true, (107289/1000000)⟩, ⟨579, true, (14907/125000)⟩, ⟨167, true, (20053/200000)⟩, ⟨469, true, (223263/1000000)⟩, ⟨467, true, (11249/62500)⟩, ⟨146, true, (24447/62500)⟩, ⟨568, true, (119739/1000000)⟩, ⟨389, true, (353041/1000000)⟩, ⟨138, true, (362157/1000000)⟩, ⟨248, true, (284949/1000000)⟩, ⟨14, true, (32271/100000)⟩, ⟨28, true, (66007/200000)⟩, ⟨269, true, (219173/1000000)⟩, ⟨168, true, (29753/200000)⟩, ⟨256, true, (60883/500000)⟩, ⟨58, true, (77507/250000)⟩, ⟨149, true, (120171/1000000)⟩, ⟨347, false, (639849/1000000)⟩, ⟨457, true, (6883/62500)⟩, ⟨456, true, (125017/1000000)⟩, ⟨126, false, (506643/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (4911/15625)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨128, false, (52124015181/62500000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨59, false, (327955489099/500000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨28, false, (250151630121/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 24, 25, 28, 31, 36, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 52, [6, 69, 45], ⟨69, true, (348631/1000000)⟩⟩, ⟨.polynomial 53, [22, 63, 14], ⟨258, true, (66901/200000)⟩⟩, ⟨.polynomial 54, [61, 58, 13], ⟨347, true, (11437/31250)⟩⟩, ⟨.polynomial 55, [62, 57, 13], ⟨349, true, (409263/1000000)⟩⟩, ⟨.polynomial 57, [7, 57, 50], ⟨139, true, (320377/1000000)⟩⟩, ⟨.polynomial 58, [61, 60, 12], ⟨378, true, (293289/1000000)⟩⟩, ⟨.polynomial 60, [55, 11, 53], ⟨148, true, (336163/1000000)⟩⟩, ⟨.polynomial 61, [16, 53, 52], ⟨169, true, (57253/200000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (57253/200000)⟩, ⟨148, true, (336163/1000000)⟩, ⟨378, true, (293289/1000000)⟩, ⟨139, true, (320377/1000000)⟩, ⟨349, true, (409263/1000000)⟩, ⟨347, true, (11437/31250)⟩, ⟨258, true, (66901/200000)⟩, ⟨69, true, (348631/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 4, [85, 24, 26, 72, 46], ⟨24, true, (611/2500)⟩⟩, ⟨.polynomial 7, [77, 4, 39, 5, 45], ⟨239, true, (232887/1000000)⟩⟩, ⟨.polynomial 63, [70, 66, 69, 13, 34], ⟨136, true, (120401/1000000)⟩⟩, ⟨.polynomial 76, [8, 4, 69, 60, 47], ⟨478, true, (150643/1000000)⟩⟩, ⟨.polynomial 64, [63, 35, 62, 5, 40], ⟨489, true, (138689/1000000)⟩⟩, ⟨.polynomial 11, [73, 61, 8, 65, 48], ⟨149, true, (6009/50000)⟩⟩, ⟨.polynomial 14, [84, 33, 13, 76, 45], ⟨689, true, (21001/125000)⟩⟩, ⟨.polynomial 73, [78, 35, 77, 27, 42], ⟨468, true, (99107/1000000)⟩⟩]
def state31 : List Endpoint := [⟨468, true, (99107/1000000)⟩, ⟨689, true, (21001/125000)⟩, ⟨149, true, (6009/50000)⟩, ⟨489, true, (138689/1000000)⟩, ⟨478, true, (150643/1000000)⟩, ⟨136, true, (120401/1000000)⟩, ⟨239, true, (232887/1000000)⟩, ⟨24, true, (611/2500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 15, [38, 78, 86, 14, 60], ⟨568, true, (11981/100000)⟩⟩, ⟨.polynomial 66, [10, 93, 32, 92, 75, 91, 53], ⟨58, true, (155221/500000)⟩⟩, ⟨.polynomial 67, [72, 36, 17, 84, 19, 80, 55], ⟨36, true, (125103/1000000)⟩⟩, ⟨.polynomial 21, [94, 22, 44, 48, 92, 79, 54], ⟨47, true, (136723/1000000)⟩⟩, ⟨.polynomial 68, [85, 9, 46, 50, 83, 77, 56], ⟨256, true, (121767/1000000)⟩⟩, ⟨.polynomial 23, [83, 22, 91, 11, 39, 75, 55], ⟨26, true, (72153/500000)⟩⟩, ⟨.polynomial 27, [16, 8, 36, 71, 75, 15, 58], ⟨789, true, (2273/20000)⟩⟩, ⟨.polynomial 70, [83, 93, 40, 78, 52, 7, 66], ⟨168, true, (148833/1000000)⟩⟩]
def state32 : List Endpoint := [⟨168, true, (148833/1000000)⟩, ⟨789, true, (2273/20000)⟩, ⟨26, true, (72153/500000)⟩, ⟨256, true, (121767/1000000)⟩, ⟨47, true, (136723/1000000)⟩, ⟨36, true, (125103/1000000)⟩, ⟨58, true, (155221/500000)⟩, ⟨568, true, (11981/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 32, [92, 16, 88, 78, 54, 34, 60], ⟨269, true, (54949/250000)⟩⟩, ⟨.polynomial 34, [86, 71, 77, 78, 85, 33, 60], ⟨479, true, (121833/1000000)⟩⟩, ⟨.polynomial 35, [4, 96, 88], ⟨28, true, (165153/500000)⟩⟩, ⟨.polynomial 71, [8, 97, 82], ⟨38, true, (311103/1000000)⟩⟩, ⟨.polynomial 36, [8, 100, 77], ⟨14, true, (322723/1000000)⟩⟩, ⟨.polynomial 37, [9, 98, 3], ⟨49, true, (87889/250000)⟩⟩, ⟨.polynomial 74, [93, 92, 14], ⟨248, true, (285107/1000000)⟩⟩, ⟨.polynomial 40, [10, 93, 14], ⟨258, true, (334577/1000000)⟩⟩]
def state33 : List Endpoint := [⟨258, true, (334577/1000000)⟩, ⟨248, true, (285107/1000000)⟩, ⟨49, true, (87889/250000)⟩, ⟨14, true, (322723/1000000)⟩, ⟨38, true, (311103/1000000)⟩, ⟨28, true, (165153/500000)⟩, ⟨479, true, (121833/1000000)⟩, ⟨269, true, (54949/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [21, 87, 8], ⟨138, true, (181117/500000)⟩⟩, ⟨.polynomial 75, [88, 87, 18], ⟨389, true, (44251/125000)⟩⟩, ⟨.polynomial 45, [83, 22, 81], ⟨148, true, (336643/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [79, 97, 105, 13, 17, 3], ⟨568, true, (1199/10000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [78, 91, 106, 17, 7, 96, 1], ⟨146, true, (195657/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [79, 92, 107, 18, 17, 34, 25], ⟨467, true, (180337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [80, 93, 108, 19, 8, 34, 25], ⟨469, true, (223713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [81, 94, 109, 20, 111, 42, 86], ⟨167, true, (100277/1000000)⟩⟩]
def state34 : List Endpoint := [⟨167, true, (100277/1000000)⟩, ⟨469, true, (223713/1000000)⟩, ⟨467, true, (180337/1000000)⟩, ⟨146, true, (195657/500000)⟩, ⟨568, true, (1199/10000)⟩, ⟨148, true, (336643/1000000)⟩, ⟨389, true, (44251/125000)⟩, ⟨138, true, (181117/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨167, true, (100277/1000000)⟩, ⟨469, true, (223713/1000000)⟩, ⟨467, true, (180337/1000000)⟩, ⟨146, true, (195657/500000)⟩, ⟨568, true, (1199/10000)⟩, ⟨148, true, (336643/1000000)⟩, ⟨389, true, (44251/125000)⟩, ⟨138, true, (181117/500000)⟩, ⟨248, true, (285107/1000000)⟩, ⟨14, true, (322723/1000000)⟩, ⟨38, true, (311103/1000000)⟩, ⟨28, true, (165153/500000)⟩, ⟨269, true, (54949/250000)⟩, ⟨168, true, (148833/1000000)⟩, ⟨789, true, (2273/20000)⟩, ⟨256, true, (121767/1000000)⟩, ⟨47, true, (136723/1000000)⟩, ⟨58, true, (155221/500000)⟩, ⟨689, true, (21001/125000)⟩, ⟨149, true, (6009/50000)⟩, ⟨24, true, (611/2500)⟩, ⟨347, true, (11437/31250)⟩, ⟨59, true, (38157/125000)⟩, ⟨39, true, (500093/1000000)⟩, ⟨37, true, (314093/1000000)⟩, ⟨137, true, (134377/1000000)⟩, ⟨27, true, (142317/1000000)⟩, ⟨347, false, (639849/1000000)⟩, ⟨457, true, (6883/62500)⟩, ⟨456, true, (125017/1000000)⟩, ⟨126, false, (506643/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (4911/15625)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨128, false, (52124015181/62500000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨59, false, (327955489099/500000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨28, false, (250151630121/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 19, 20, 22, 25, 26, 31, 37, 40, 41, 42, 43, 44, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [44, 52, 75, 16, 22, 53, 51], ⟨579, true, (59631/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [44, 0, 73, 77, 74, 5, 19], ⟨678, true, (107449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [44, 64, 68, 72, 28, 26, 18], ⟨67, true, (162759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [42, 55, 28, 24, 64, 8], ⟨478, true, (37711/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [40, 54, 0, 56, 24, 84, 15], ⟨27, true, (28491/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [41, 55, 1, 57, 68, 12], ⟨137, true, (67193/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [41, 20, 55, 56, 38, 16, 29], ⟨37, true, (314163/1000000)⟩⟩, ⟨.polynomial 50, [0, 79, 63], ⟨39, true, (500163/1000000)⟩⟩]
def state35 : List Endpoint := [⟨39, true, (500163/1000000)⟩, ⟨37, true, (314163/1000000)⟩, ⟨137, true, (67193/500000)⟩, ⟨27, true, (28491/200000)⟩, ⟨478, true, (37711/250000)⟩, ⟨67, true, (162759/1000000)⟩, ⟨678, true, (107449/1000000)⟩, ⟨579, true, (59631/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [84, 80, 7], ⟨59, true, (152631/500000)⟩⟩, ⟨.polynomial 52, [6, 81, 57], ⟨69, true, (348759/1000000)⟩⟩, ⟨.polynomial 53, [25, 75, 14], ⟨258, true, (334667/1000000)⟩⟩, ⟨.polynomial 54, [73, 70, 13], ⟨347, true, (366337/1000000)⟩⟩, ⟨.polynomial 55, [74, 69, 13], ⟨349, true, (409713/1000000)⟩⟩, ⟨.polynomial 57, [7, 69, 62], ⟨139, true, (160193/500000)⟩⟩, ⟨.polynomial 58, [73, 72, 12], ⟨378, true, (293449/1000000)⟩⟩, ⟨.polynomial 60, [67, 11, 65], ⟨148, true, (84211/250000)⟩⟩]
def state36 : List Endpoint := [⟨148, true, (84211/250000)⟩, ⟨378, true, (293449/1000000)⟩, ⟨139, true, (160193/500000)⟩, ⟨349, true, (409713/1000000)⟩, ⟨347, true, (366337/1000000)⟩, ⟨258, true, (334667/1000000)⟩, ⟨69, true, (348759/1000000)⟩, ⟨59, true, (152631/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 61, [16, 65, 64], ⟨169, true, (286277/1000000)⟩⟩, ⟨.polynomial 4, [97, 25, 28, 84, 58], ⟨24, true, (15287/62500)⟩⟩, ⟨.polynomial 7, [89, 4, 51, 5, 57], ⟨239, true, (116517/500000)⟩⟩, ⟨.polynomial 63, [82, 78, 81, 13, 46], ⟨136, true, (120403/1000000)⟩⟩, ⟨.polynomial 76, [8, 4, 81, 72, 59], ⟨478, true, (18883/125000)⟩⟩, ⟨.polynomial 64, [75, 40, 74, 5, 52], ⟨489, true, (138899/1000000)⟩⟩, ⟨.polynomial 11, [85, 73, 8, 77, 60], ⟨149, true, (120181/1000000)⟩⟩, ⟨.polynomial 14, [96, 35, 13, 88, 57], ⟨689, true, (16823/100000)⟩⟩]
def state37 : List Endpoint := [⟨689, true, (16823/100000)⟩, ⟨149, true, (120181/1000000)⟩, ⟨489, true, (138899/1000000)⟩, ⟨478, true, (18883/125000)⟩, ⟨136, true, (120403/1000000)⟩, ⟨239, true, (116517/500000)⟩, ⟨24, true, (15287/62500)⟩, ⟨169, true, (286277/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 73, [90, 37, 89, 27, 54], ⟨468, true, (1983/20000)⟩⟩, ⟨.polynomial 15, [42, 90, 98, 14, 72], ⟨568, true, (119917/1000000)⟩⟩, ⟨.polynomial 66, [10, 105, 33, 104, 87, 103, 65], ⟨58, true, (77719/250000)⟩⟩, ⟨.polynomial 67, [84, 38, 17, 96, 19, 92, 67], ⟨36, true, (125153/1000000)⟩⟩, ⟨.polynomial 21, [106, 22, 56, 60, 104, 91, 66], ⟨47, true, (5469/40000)⟩⟩, ⟨.polynomial 68, [97, 9, 58, 62, 95, 89, 68], ⟨256, true, (15221/125000)⟩⟩, ⟨.polynomial 23, [95, 22, 103, 11, 41, 87, 67], ⟨26, true, (36093/250000)⟩⟩, ⟨.polynomial 27, [16, 8, 37, 83, 87, 15, 70], ⟨789, true, (14231/125000)⟩⟩]
def state38 : List Endpoint := [⟨789, true, (14231/125000)⟩, ⟨26, true, (36093/250000)⟩, ⟨256, true, (15221/125000)⟩, ⟨47, true, (5469/40000)⟩, ⟨36, true, (125153/1000000)⟩, ⟨58, true, (77719/250000)⟩, ⟨568, true, (119917/1000000)⟩, ⟨468, true, (1983/20000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨789, true, (14231/125000)⟩, ⟨26, true, (36093/250000)⟩, ⟨256, true, (15221/125000)⟩, ⟨47, true, (5469/40000)⟩, ⟨36, true, (125153/1000000)⟩, ⟨58, true, (77719/250000)⟩, ⟨568, true, (119917/1000000)⟩, ⟨468, true, (1983/20000)⟩, ⟨689, true, (16823/100000)⟩, ⟨149, true, (120181/1000000)⟩, ⟨489, true, (138899/1000000)⟩, ⟨478, true, (18883/125000)⟩, ⟨136, true, (120403/1000000)⟩, ⟨24, true, (15287/62500)⟩, ⟨169, true, (286277/1000000)⟩, ⟨349, true, (409713/1000000)⟩, ⟨347, true, (366337/1000000)⟩, ⟨59, true, (152631/500000)⟩, ⟨39, true, (500163/1000000)⟩, ⟨37, true, (314163/1000000)⟩, ⟨137, true, (67193/500000)⟩, ⟨27, true, (28491/200000)⟩, ⟨579, true, (59631/500000)⟩, ⟨469, true, (223713/1000000)⟩, ⟨14, true, (322723/1000000)⟩, ⟨457, true, (6883/62500)⟩, ⟨126, false, (506643/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (4911/15625)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨128, false, (52124015181/62500000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨59, false, (327955489099/500000000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨28, false, (250151630121/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 20, 23, 24, 25, 26, 27, 31, 33, 41, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 70, [57, 66, 24, 53, 28, 7, 41], ⟨168, true, (148849/1000000)⟩⟩, ⟨.polynomial 32, [65, 15, 62, 53, 30, 24, 36], ⟨269, true, (27493/125000)⟩⟩, ⟨.polynomial 34, [60, 46, 52, 53, 59, 24, 36], ⟨479, true, (121837/1000000)⟩⟩, ⟨.polynomial 35, [4, 69, 62], ⟨28, true, (82593/250000)⟩⟩, ⟨.polynomial 71, [8, 70, 57], ⟨38, true, (311153/1000000)⟩⟩, ⟨.polynomial 36, [8, 73, 52], ⟨14, true, (12909/40000)⟩⟩, ⟨.polynomial 37, [9, 71, 3], ⟨49, true, (175781/500000)⟩⟩, ⟨.polynomial 74, [67, 66, 14], ⟨248, true, (5703/20000)⟩⟩]
def state39 : List Endpoint := [⟨248, true, (5703/20000)⟩, ⟨49, true, (175781/500000)⟩, ⟨14, true, (12909/40000)⟩, ⟨38, true, (311153/1000000)⟩, ⟨28, true, (82593/250000)⟩, ⟨479, true, (121837/1000000)⟩, ⟨269, true, (27493/125000)⟩, ⟨168, true, (148849/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [10, 67, 14], ⟨258, true, (66937/200000)⟩⟩, ⟨.polynomial 44, [21, 62, 8], ⟨138, true, (90563/250000)⟩⟩, ⟨.polynomial 75, [63, 62, 18], ⟨389, true, (35423/100000)⟩⟩, ⟨.polynomial 45, [58, 22, 56], ⟨148, true, (42133/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [54, 71, 78, 13, 17, 3], ⟨568, true, (120001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [53, 66, 79, 17, 7, 70, 1], ⟨146, true, (48927/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 67, 80, 18, 17, 30, 25], ⟨467, true, (180501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [55, 68, 81, 19, 8, 30, 25], ⟨469, true, (22393/100000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (22393/100000)⟩, ⟨467, true, (180501/1000000)⟩, ⟨146, true, (48927/125000)⟩, ⟨568, true, (120001/1000000)⟩, ⟨148, true, (42133/125000)⟩, ⟨389, true, (35423/100000)⟩, ⟨138, true, (90563/250000)⟩, ⟨258, true, (66937/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [55, 38, 81, 85, 82, 3, 24], ⟨678, true, (21499/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 73, 77, 80, 38, 36, 20], ⟨67, true, (16279/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [53, 65, 38, 34, 73, 6], ⟨478, true, (151157/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [51, 64, 0, 66, 32, 92, 15], ⟨27, true, (17811/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [52, 65, 1, 67, 77, 10], ⟨137, true, (134389/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [52, 21, 65, 66, 49, 16, 39], ⟨37, true, (15709/50000)⟩⟩, ⟨.polynomial 50, [0, 87, 73], ⟨39, true, (25009/50000)⟩⟩, ⟨.polynomial 52, [5, 88, 66], ⟨69, true, (34879/100000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (34879/100000)⟩, ⟨39, true, (25009/50000)⟩, ⟨37, true, (15709/50000)⟩, ⟨137, true, (134389/1000000)⟩, ⟨27, true, (17811/125000)⟩, ⟨478, true, (151157/1000000)⟩, ⟨67, true, (16279/100000)⟩, ⟨678, true, (21499/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 53, [26, 83, 11], ⟨258, true, (334769/1000000)⟩⟩, ⟨.polynomial 54, [81, 79, 10], ⟨347, true, (366501/1000000)⟩⟩, ⟨.polynomial 55, [82, 78, 10], ⟨349, true, (40993/100000)⟩⟩, ⟨.polynomial 57, [6, 78, 71], ⟨139, true, (320389/1000000)⟩⟩, ⟨.polynomial 58, [82, 81, 11], ⟨378, true, (58699/200000)⟩⟩, ⟨.polynomial 60, [76, 10, 74], ⟨148, true, (337157/1000000)⟩⟩, ⟨.polynomial 4, [103, 22, 26, 91, 67], ⟨24, true, (244639/1000000)⟩⟩, ⟨.polynomial 7, [95, 3, 60, 4, 66], ⟨239, true, (14569/62500)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (14569/62500)⟩, ⟨24, true, (244639/1000000)⟩, ⟨148, true, (337157/1000000)⟩, ⟨378, true, (58699/200000)⟩, ⟨139, true, (320389/1000000)⟩, ⟨349, true, (40993/100000)⟩, ⟨347, true, (366501/1000000)⟩, ⟨258, true, (334769/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨239, true, (14569/62500)⟩, ⟨24, true, (244639/1000000)⟩, ⟨148, true, (337157/1000000)⟩, ⟨378, true, (58699/200000)⟩, ⟨139, true, (320389/1000000)⟩, ⟨349, true, (40993/100000)⟩, ⟨347, true, (366501/1000000)⟩, ⟨258, true, (334769/1000000)⟩, ⟨69, true, (34879/100000)⟩, ⟨39, true, (25009/50000)⟩, ⟨37, true, (15709/50000)⟩, ⟨137, true, (134389/1000000)⟩, ⟨27, true, (17811/125000)⟩, ⟨146, true, (48927/125000)⟩, ⟨389, true, (35423/100000)⟩, ⟨138, true, (90563/250000)⟩, ⟨49, true, (175781/500000)⟩, ⟨14, true, (12909/40000)⟩, ⟨28, true, (82593/250000)⟩, ⟨479, true, (121837/1000000)⟩, ⟨269, true, (27493/125000)⟩, ⟨168, true, (148849/1000000)⟩, ⟨256, true, (15221/125000)⟩, ⟨47, true, (5469/40000)⟩, ⟨58, true, (77719/250000)⟩, ⟨149, true, (120181/1000000)⟩, ⟨136, true, (120403/1000000)⟩, ⟨59, true, (152631/500000)⟩, ⟨579, true, (59631/500000)⟩, ⟨457, true, (6883/62500)⟩, ⟨126, false, (506643/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (4911/15625)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨59, false, (327955489099/500000000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨28, false, (250151630121/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 21, 22, 25, 26, 28, 29, 30, 31, 34, 35, 37, 41, 44, 49, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 76, [6, 2, 58, 50, 39], ⟨478, true, (151259/1000000)⟩⟩, ⟨.polynomial 64, [53, 26, 52, 3, 32], ⟨489, true, (69497/500000)⟩⟩, ⟨.polynomial 11, [62, 51, 6, 55, 40], ⟨149, true, (60091/500000)⟩⟩, ⟨.polynomial 14, [70, 23, 11, 64, 37], ⟨689, true, (168283/1000000)⟩⟩, ⟨.polynomial 73, [66, 25, 65, 17, 34], ⟨468, true, (99171/1000000)⟩⟩, ⟨.polynomial 15, [29, 66, 72, 12, 50], ⟨568, true, (120017/1000000)⟩⟩, ⟨.polynomial 66, [8, 78, 21, 77, 64, 76, 45], ⟨58, true, (9721/31250)⟩⟩, ⟨.polynomial 67, [62, 25, 15, 70, 16, 68, 47], ⟨36, true, (25033/200000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (25033/200000)⟩, ⟨58, true, (9721/31250)⟩, ⟨568, true, (120017/1000000)⟩, ⟨468, true, (99171/1000000)⟩, ⟨689, true, (168283/1000000)⟩, ⟨149, true, (60091/500000)⟩, ⟨489, true, (69497/500000)⟩, ⟨478, true, (151259/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 23, [69, 17, 75, 8, 26, 63, 45], ⟨26, true, (144393/1000000)⟩⟩, ⟨.polynomial 27, [12, 6, 23, 59, 63, 11, 48], ⟨789, true, (14239/125000)⟩⟩, ⟨.polynomial 70, [70, 77, 27, 66, 42, 5, 54], ⟨168, true, (148857/1000000)⟩⟩, ⟨.polynomial 35, [2, 78, 72], ⟨28, true, (330393/1000000)⟩⟩, ⟨.polynomial 71, [4, 79, 68], ⟨38, true, (62233/200000)⟩⟩, ⟨.polynomial 40, [35, 74, 7], ⟨258, true, (66957/200000)⟩⟩, ⟨.polynomial 44, [40, 70, 3], ⟨138, true, (18113/50000)⟩⟩, ⟨.polynomial 75, [71, 70, 11], ⟨389, true, (354283/1000000)⟩⟩]
def state44 : List Endpoint := [⟨389, true, (354283/1000000)⟩, ⟨138, true, (18113/50000)⟩, ⟨258, true, (66957/200000)⟩, ⟨38, true, (62233/200000)⟩, ⟨28, true, (330393/1000000)⟩, ⟨168, true, (148857/1000000)⟩, ⟨789, true, (14239/125000)⟩, ⟨26, true, (144393/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [66, 15, 64], ⟨148, true, (337259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [62, 78, 84, 8, 10, 3], ⟨568, true, (15007/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [61, 74, 85, 10, 41, 24, 17], ⟨467, true, (5643/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [62, 75, 86, 11, 35, 24, 17], ⟨469, true, (224029/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [62, 48, 86, 89, 87, 2, 16], ⟨678, true, (10751/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 80, 83, 85, 33, 31, 44], ⟨67, true, (162797/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [61, 72, 33, 28, 80, 5], ⟨478, true, (75651/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [59, 71, 0, 73, 24, 96, 11], ⟨27, true, (142497/1000000)⟩⟩]
def state45 : List Endpoint := [⟨27, true, (142497/1000000)⟩, ⟨478, true, (75651/500000)⟩, ⟨67, true, (162797/1000000)⟩, ⟨678, true, (10751/100000)⟩, ⟨469, true, (224029/1000000)⟩, ⟨467, true, (5643/31250)⟩, ⟨568, true, (15007/125000)⟩, ⟨148, true, (337259/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨27, true, (142497/1000000)⟩, ⟨478, true, (75651/500000)⟩, ⟨67, true, (162797/1000000)⟩, ⟨678, true, (10751/100000)⟩, ⟨469, true, (224029/1000000)⟩, ⟨467, true, (5643/31250)⟩, ⟨389, true, (354283/1000000)⟩, ⟨138, true, (18113/50000)⟩, ⟨38, true, (62233/200000)⟩, ⟨28, true, (330393/1000000)⟩, ⟨789, true, (14239/125000)⟩, ⟨149, true, (60091/500000)⟩, ⟨39, true, (25009/50000)⟩, ⟨479, true, (121837/1000000)⟩, ⟨59, true, (152631/500000)⟩, ⟨457, true, (6883/62500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 14, 21, 33, 43, 51, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [20, 29, 1, 31, 40, 7], ⟨137, true, (13439/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [20, 11, 29, 30, 18, 9, 13], ⟨37, true, (39273/125000)⟩⟩, ⟨.polynomial 50, [0, 48, 36], ⟨39, true, (62523/125000)⟩⟩, ⟨.polynomial 52, [5, 49, 30], ⟨69, true, (348797/1000000)⟩⟩, ⟨.polynomial 54, [43, 41, 9], ⟨347, true, (22911/62500)⟩⟩, ⟨.polynomial 55, [44, 40, 9], ⟨349, true, (410029/1000000)⟩⟩, ⟨.polynomial 57, [5, 40, 34], ⟨139, true, (32039/100000)⟩⟩, ⟨.polynomial 58, [44, 43, 10], ⟨378, true, (29351/100000)⟩⟩]
def state46 : List Endpoint := [⟨378, true, (29351/100000)⟩, ⟨139, true, (32039/100000)⟩, ⟨349, true, (410029/1000000)⟩, ⟨347, true, (22911/62500)⟩, ⟨69, true, (348797/1000000)⟩, ⟨39, true, (62523/125000)⟩, ⟨37, true, (39273/125000)⟩, ⟨137, true, (13439/100000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 60, [39, 9, 37], ⟨148, true, (168651/500000)⟩⟩, ⟨.polynomial 7, [54, 2, 27, 3, 32], ⟨239, true, (14571/62500)⟩⟩, ⟨.polynomial 76, [5, 1, 48, 41, 33], ⟨478, true, (151349/1000000)⟩⟩, ⟨.polynomial 64, [44, 22, 43, 2, 27], ⟨489, true, (139039/1000000)⟩⟩, ⟨.polynomial 67, [47, 21, 8, 55, 9, 53, 36], ⟨36, true, (7823/62500)⟩⟩, ⟨.polynomial 21, [63, 12, 28, 30, 62, 53, 35], ⟨47, true, (68363/500000)⟩⟩, ⟨.polynomial 23, [55, 11, 61, 4, 23, 49, 35], ⟨26, true, (144401/1000000)⟩⟩, ⟨.polynomial 27, [7, 26, 21, 46, 49, 6, 38], ⟨789, true, (22787/200000)⟩⟩]
def state47 : List Endpoint := [⟨789, true, (22787/200000)⟩, ⟨26, true, (144401/1000000)⟩, ⟨47, true, (68363/500000)⟩, ⟨36, true, (7823/62500)⟩, ⟨489, true, (139039/1000000)⟩, ⟨478, true, (151349/1000000)⟩, ⟨239, true, (14571/62500)⟩, ⟨148, true, (168651/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 35, [1, 63, 57], ⟨28, true, (330401/1000000)⟩⟩, ⟨.polynomial 71, [4, 64, 53], ⟨38, true, (4862/15625)⟩⟩, ⟨.polynomial 37, [4, 64, 31], ⟨49, true, (351563/1000000)⟩⟩, ⟨.polynomial 45, [50, 8, 48], ⟨148, true, (337349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [46, 56, 67, 7, 6, 15, 9], ⟨467, true, (45153/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [47, 57, 68, 8, 2, 15, 9], ⟨469, true, (56019/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 61, 64, 66, 22, 20, 8], ⟨67, true, (407/2500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [46, 54, 22, 18, 61, 3], ⟨478, true, (18921/125000)⟩⟩]
def state48 : List Endpoint := [⟨478, true, (18921/125000)⟩, ⟨67, true, (407/2500)⟩, ⟨469, true, (56019/250000)⟩, ⟨467, true, (45153/250000)⟩, ⟨148, true, (337349/1000000)⟩, ⟨49, true, (351563/1000000)⟩, ⟨38, true, (4862/15625)⟩, ⟨28, true, (330401/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [43, 8, 52, 53, 41, 6, 21], ⟨37, true, (62837/200000)⟩⟩, ⟨.polynomial 50, [0, 71, 59], ⟨39, true, (100037/200000)⟩⟩, ⟨.polynomial 52, [3, 72, 53], ⟨69, true, (218/625)⟩⟩, ⟨.polynomial 54, [66, 64, 6], ⟨347, true, (91653/250000)⟩⟩, ⟨.polynomial 55, [67, 63, 6], ⟨349, true, (102519/250000)⟩⟩, ⟨.polynomial 60, [60, 5, 58], ⟨148, true, (42171/125000)⟩⟩, ⟨.polynomial 7, [75, 23, 48, 1, 53], ⟨239, true, (233151/1000000)⟩⟩, ⟨.polynomial 76, [3, 1, 69, 62, 54], ⟨478, true, (15139/100000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (15139/100000)⟩, ⟨239, true, (233151/1000000)⟩, ⟨148, true, (42171/125000)⟩, ⟨349, true, (102519/250000)⟩, ⟨347, true, (91653/250000)⟩, ⟨69, true, (218/625)⟩, ⟨39, true, (100037/200000)⟩, ⟨37, true, (62837/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨478, true, (15139/100000)⟩, ⟨239, true, (233151/1000000)⟩, ⟨148, true, (42171/125000)⟩, ⟨349, true, (102519/250000)⟩, ⟨347, true, (91653/250000)⟩, ⟨69, true, (218/625)⟩, ⟨39, true, (100037/200000)⟩, ⟨49, true, (351563/1000000)⟩, ⟨28, true, (330401/1000000)⟩, ⟨47, true, (68363/500000)⟩, ⟨139, true, (32039/100000)⟩, ⟨137, true, (13439/100000)⟩, ⟨149, true, (60091/500000)⟩, ⟨59, true, (152631/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨289, false, (54767/62500)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 13, 15, 18, 25, 31, 43, 46, 48, 50, 53, 55, 56, 58, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 64, [24, 12, 23, 2, 14], ⟨489, true, (139059/1000000)⟩⟩, ⟨.polynomial 67, [26, 9, 6, 33, 7, 32, 19], ⟨36, true, (125169/1000000)⟩⟩, ⟨.polynomial 23, [33, 8, 38, 3, 10, 27, 18], ⟨26, true, (36101/250000)⟩⟩, ⟨.polynomial 35, [0, 39, 34], ⟨28, true, (82601/250000)⟩⟩, ⟨.polynomial 45, [26, 4, 24], ⟨148, true, (33739/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [24, 31, 41, 3, 14, 9, 5], ⟨467, true, (45157/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [25, 32, 42, 4, 13, 9, 5], ⟨469, true, (224097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [24, 29, 18, 11, 35, 2], ⟨478, true, (151399/1000000)⟩⟩]
def state50 : List Endpoint := [⟨478, true, (151399/1000000)⟩, ⟨469, true, (224097/1000000)⟩, ⟨467, true, (45157/250000)⟩, ⟨148, true, (33739/100000)⟩, ⟨28, true, (82601/250000)⟩, ⟨26, true, (36101/250000)⟩, ⟨36, true, (125169/1000000)⟩, ⟨489, true, (139059/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 54, [37, 35, 2], ⟨347, true, (91657/250000)⟩⟩, ⟨.polynomial 55, [38, 34, 2], ⟨349, true, (410097/1000000)⟩⟩, ⟨.polynomial 60, [32, 2, 30], ⟨148, true, (337399/1000000)⟩⟩, ⟨.polynomial 7, [45, 21, 26, 1, 28], ⟨239, true, (233157/1000000)⟩⟩, ⟨.polynomial 76, [3, 1, 40, 34, 29], ⟨478, true, (151409/1000000)⟩⟩, ⟨.polynomial 67, [38, 9, 18, 45, 19, 44, 31], ⟨36, true, (12517/100000)⟩⟩, ⟨.polynomial 23, [45, 20, 50, 2, 10, 39, 30], ⟨26, true, (28881/200000)⟩⟩, ⟨.polynomial 35, [0, 51, 46], ⟨28, true, (66081/200000)⟩⟩]
def state51 : List Endpoint := [⟨28, true, (66081/200000)⟩, ⟨26, true, (28881/200000)⟩, ⟨36, true, (12517/100000)⟩, ⟨478, true, (151409/1000000)⟩, ⟨239, true, (233157/1000000)⟩, ⟨148, true, (337399/1000000)⟩, ⟨349, true, (410097/1000000)⟩, ⟨347, true, (91657/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨28, true, (66081/200000)⟩, ⟨36, true, (12517/100000)⟩, ⟨478, true, (151409/1000000)⟩, ⟨59, true, (152631/500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 2, 3, 29, 36, 37, 38, 42, 44, 45, 46, 47, 49, 51, 52, 53, 54, 55] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 71, [1, 14, 7], ⟨38, true, (31117/100000)⟩⟩, ⟨.polynomial 45, [7, 3, 5], ⟨148, true, (337409/1000000)⟩⟩]
def state52 : List Endpoint := [⟨148, true, (337409/1000000)⟩, ⟨38, true, (31117/100000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-66081/200000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-31117/100000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-152631/500000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-337409/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (66081/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((66081/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (31117/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((31117/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (152631/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((152631/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (337409/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((337409/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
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
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((41487/250000),(114889/250000)), ((26319/200000),(448463/1000000)), ((558427/1000000),(172361/200000)), ((549459/1000000),(172361/200000)), ((558427/1000000),(172361/200000)), ((549459/1000000),(872657/1000000)), ((455297/1000000),(8253/10000)), ((34051/200000),(218609/500000)), ((39043/250000),(104511/200000)), ((449653/1000000),(389227/500000)), ((759701/1000000),1), ((95219/500000),(264171/500000)), ((26319/200000),(248701/500000)), ((23287/31250),1)]

def box0 : Box := [((15049/100000),(467861/1000000)), ((128217/1000000),(464669/1000000)), ((537293/1000000),(433229/500000)), ((268709/500000),(872637/1000000)), ((537293/1000000),(872637/1000000)), ((537293/1000000),(437911/500000)), ((112491/250000),(208417/250000)), ((62089/500000),(462749/1000000)), ((146781/1000000),(68709/125000)), ((109947/250000),(97797/125000)), ((74371/100000),1), ((17623/100000),(107209/200000)), ((128217/1000000),(513299/1000000)), ((74371/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(15049/100000)⟩, ⟨1,1,true,(128217/1000000)⟩, ⟨2,11,true,(17623/100000)⟩, ⟨3,12,false,(513299/1000000)⟩, ⟨4,12,true,(128217/1000000)⟩, ⟨5,2,false,(433229/500000)⟩, ⟨6,3,true,(268709/500000)⟩, ⟨7,11,false,(107209/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((15049/100000),(467861/1000000)), ((128217/1000000),(464669/1000000)), ((537293/1000000),(433229/500000)), ((268709/500000),(872637/1000000)), ((537293/1000000),(872637/1000000)), ((537293/1000000),(875071/1000000)), ((112491/250000),(830701/1000000)), ((158999/1000000),(91219/200000)), ((147687/1000000),(269467/500000)), ((109947/250000),(390857/500000)), ((74371/100000),1), ((17623/100000),(107209/200000)), ((128217/1000000),(513299/1000000)), ((74371/100000),1)]
def cutGroup1 : List Cut := [⟨8,5,false,(875071/1000000)⟩, ⟨9,7,true,(5039/40000)⟩, ⟨10,6,false,(830701/1000000)⟩, ⟨11,9,false,(390857/500000)⟩, ⟨12,8,false,(269467/500000)⟩, ⟨13,7,false,(91219/200000)⟩, ⟨14,8,true,(147687/1000000)⟩, ⟨15,7,true,(158999/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15049/100000),(463111/1000000)), ((25707/200000),(464669/1000000)), ((537293/1000000),(433229/500000)), ((268709/500000),(433229/500000)), ((268709/500000),(433229/500000)), ((268709/500000),(34961/40000)), ((112491/250000),(830701/1000000)), ((158999/1000000),(91219/200000)), ((147687/1000000),(269467/500000)), ((109947/250000),(390857/500000)), ((74371/100000),1), ((17623/100000),(107209/200000)), ((25707/200000),(513299/1000000)), ((74371/100000),1)]
def cutGroup2 : List Cut := [⟨16,5,true,(268709/500000)⟩, ⟨17,4,false,(433229/500000)⟩, ⟨18,5,false,(34961/40000)⟩, ⟨19,12,true,(25707/200000)⟩, ⟨20,1,true,(25707/200000)⟩, ⟨21,3,false,(433229/500000)⟩, ⟨21,4,true,(268709/500000)⟩, ⟨22,0,false,(463111/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15049/100000),(463111/1000000)), ((25707/200000),(227319/500000)), ((537293/1000000),(433229/500000)), ((542229/1000000),(433229/500000)), ((1369/2500),(433229/500000)), ((542229/1000000),(34961/40000)), ((450951/1000000),(830701/1000000)), ((158999/1000000),(91219/200000)), ((147687/1000000),(269467/500000)), ((223927/500000),(390857/500000)), ((23251/31250),1), ((17623/100000),(107209/200000)), ((25707/200000),(513299/1000000)), ((23251/31250),1)]
def cutGroup3 : List Cut := [⟨22,4,true,(1369/2500)⟩, ⟨23,1,false,(227319/500000)⟩, ⟨23,3,true,(542229/1000000)⟩, ⟨24,6,true,(450951/1000000)⟩, ⟨25,9,true,(223927/500000)⟩, ⟨26,10,true,(23251/31250)⟩, ⟨26,13,true,(23251/31250)⟩, ⟨27,5,true,(542229/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((79487/500000),(463111/1000000)), ((6503/50000),(227319/500000)), ((1369/2500),(4317/5000)), ((542229/1000000),(433229/500000)), ((1369/2500),(433229/500000)), ((542229/1000000),(34961/40000)), ((450951/1000000),(830701/1000000)), ((158999/1000000),(91219/200000)), ((147687/1000000),(269467/500000)), ((223927/500000),(390857/500000)), ((375931/500000),1), ((185643/1000000),(107209/200000)), ((6503/50000),(100699/200000)), ((23251/31250),1)]
def cutGroup4 : List Cut := [⟨28,2,true,(1369/2500)⟩, ⟨0,0,true,(79487/500000)⟩, ⟨1,1,true,(6503/50000)⟩, ⟨2,11,true,(185643/1000000)⟩, ⟨3,12,false,(100699/200000)⟩, ⟨4,12,true,(6503/50000)⟩, ⟨5,2,false,(4317/5000)⟩, ⟨5,10,true,(375931/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((79487/500000),(463111/1000000)), ((6503/50000),(227319/500000)), ((1369/2500),(4317/5000)), ((68159/125000),(433229/500000)), ((1369/2500),(433229/500000)), ((542229/1000000),(87371/100000)), ((450951/1000000),(206993/250000)), ((158999/1000000),(444887/1000000)), ((38813/250000),(105771/200000)), ((223927/500000),(779639/1000000)), ((375931/500000),1), ((185643/1000000),(530927/1000000)), ((6503/50000),(100699/200000)), ((23251/31250),1)]
def cutGroup5 : List Cut := [⟨6,3,true,(68159/125000)⟩, ⟨7,11,false,(530927/1000000)⟩, ⟨8,5,false,(87371/100000)⟩, ⟨10,6,false,(206993/250000)⟩, ⟨11,9,false,(779639/1000000)⟩, ⟨12,8,false,(105771/200000)⟩, ⟨13,7,false,(444887/1000000)⟩, ⟨14,8,true,(38813/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((79487/500000),(230419/500000)), ((130213/1000000),(227319/500000)), ((1369/2500),(4317/5000)), ((68159/125000),(4317/5000)), ((1369/2500),(4317/5000)), ((68159/125000),(873183/1000000)), ((450951/1000000),(206993/250000)), ((166939/1000000),(444887/1000000)), ((38813/250000),(105771/200000)), ((223927/500000),(779639/1000000)), ((375931/500000),1), ((185643/1000000),(530927/1000000)), ((130213/1000000),(100699/200000)), ((23251/31250),1)]
def cutGroup6 : List Cut := [⟨15,7,true,(166939/1000000)⟩, ⟨16,5,true,(68159/125000)⟩, ⟨17,4,false,(4317/5000)⟩, ⟨18,5,false,(873183/1000000)⟩, ⟨19,12,true,(130213/1000000)⟩, ⟨20,1,true,(130213/1000000)⟩, ⟨21,3,false,(4317/5000)⟩, ⟨22,0,false,(230419/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((79487/500000),(230419/500000)), ((130213/1000000),(450593/1000000)), ((276753/500000),(4317/5000)), ((545373/1000000),(4317/5000)), ((276753/500000),(4317/5000)), ((545373/1000000),(873183/1000000)), ((453427/1000000),(206993/250000)), ((166939/1000000),(444887/1000000)), ((38813/250000),(105771/200000)), ((112317/250000),(779639/1000000)), ((375931/500000),1), ((185643/1000000),(530927/1000000)), ((130213/1000000),(100699/200000)), ((93079/125000),1)]
def cutGroup7 : List Cut := [⟨22,4,true,(276753/500000)⟩, ⟨23,1,false,(450593/1000000)⟩, ⟨23,3,true,(545373/1000000)⟩, ⟨24,6,true,(453427/1000000)⟩, ⟨25,9,true,(112317/250000)⟩, ⟨26,13,true,(93079/125000)⟩, ⟨27,5,true,(545373/1000000)⟩, ⟨28,2,true,(276753/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((41487/250000),(230419/500000)), ((65749/500000),(450593/1000000)), ((276753/500000),(172361/200000)), ((549459/1000000),(4317/5000)), ((276753/500000),(4317/5000)), ((545373/1000000),(873183/1000000)), ((453427/1000000),(206993/250000)), ((166939/1000000),(444887/1000000)), ((38813/250000),(105771/200000)), ((112317/250000),(779639/1000000)), ((759701/1000000),1), ((95219/500000),(530927/1000000)), ((65749/500000),(248701/500000)), ((93079/125000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(41487/250000)⟩, ⟨1,1,true,(65749/500000)⟩, ⟨2,11,true,(95219/500000)⟩, ⟨3,12,false,(248701/500000)⟩, ⟨4,12,true,(65749/500000)⟩, ⟨5,2,false,(172361/200000)⟩, ⟨5,10,true,(759701/1000000)⟩, ⟨6,3,true,(549459/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((41487/250000),(230419/500000)), ((65749/500000),(450593/1000000)), ((276753/500000),(172361/200000)), ((549459/1000000),(4317/5000)), ((276753/500000),(4317/5000)), ((545373/1000000),(436467/500000)), ((453427/1000000),(8253/10000)), ((34051/200000),(218609/500000)), ((39043/250000),(104511/200000)), ((112317/250000),(389227/500000)), ((759701/1000000),1), ((95219/500000),(264171/500000)), ((65749/500000),(248701/500000)), ((93079/125000),1)]
def cutGroup9 : List Cut := [⟨7,11,false,(264171/500000)⟩, ⟨8,5,false,(436467/500000)⟩, ⟨10,6,false,(8253/10000)⟩, ⟨11,9,false,(389227/500000)⟩, ⟨12,8,false,(104511/200000)⟩, ⟨13,7,false,(218609/500000)⟩, ⟨14,8,true,(39043/250000)⟩, ⟨15,7,true,(34051/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((41487/250000),(114889/250000)), ((26319/200000),(450593/1000000)), ((276753/500000),(172361/200000)), ((549459/1000000),(172361/200000)), ((558427/1000000),(172361/200000)), ((549459/1000000),(872657/1000000)), ((453427/1000000),(8253/10000)), ((34051/200000),(218609/500000)), ((39043/250000),(104511/200000)), ((112317/250000),(389227/500000)), ((759701/1000000),1), ((95219/500000),(264171/500000)), ((26319/200000),(248701/500000)), ((93079/125000),1)]
def cutGroup10 : List Cut := [⟨16,5,true,(549459/1000000)⟩, ⟨17,4,false,(172361/200000)⟩, ⟨18,5,false,(872657/1000000)⟩, ⟨19,12,true,(26319/200000)⟩, ⟨20,1,true,(26319/200000)⟩, ⟨21,3,false,(172361/200000)⟩, ⟨22,0,false,(114889/250000)⟩, ⟨22,4,true,(558427/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,1,false,(448463/1000000)⟩, ⟨24,6,true,(455297/1000000)⟩, ⟨25,9,true,(449653/1000000)⟩, ⟨26,13,true,(23287/31250)⟩, ⟨28,2,true,(558427/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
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
    (hbox : BoundsRppmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  exact coordinate_bounds p hbox hs hstate52


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,9) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((40086580173/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-63235324717/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-16099271569/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4584746823/100000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-10709926133/200000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-80108070871/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((6677131731/125000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((8152212123/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-37934579449/500000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-1121/31250))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-45302629809/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-3075538269/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩]) ht12 (by rfl)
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
  exact ht21

def seeds : List Endpoint := [⟨189, false, (314559381721/500000000000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨138, false, (136076441499/200000000000)⟩, ⟨135, false, (172361/200000)⟩, ⟨349, false, (10117736897/12500000000)⟩, ⟨348, false, (296457540291/1000000000000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨129, false, (491169960923/1000000000000)⟩, ⟨128, false, (33093874703/40000000000)⟩, ⟨125, false, (404584394847/500000000000)⟩, ⟨248, false, (116603691927/200000000000)⟩, ⟨124, false, (43561446553/50000000000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨89, false, (16616584769/20000000000)⟩, ⟨59, false, (15225827773/25000000000)⟩, ⟨15, false, (121809069949/200000000000)⟩, ⟨14, false, (706709/1000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨29, false, (117738302771/250000000000)⟩, ⟨28, false, (245201987959/500000000000)⟩, ⟨25, false, (79802099519/125000000000)⟩, ⟨24, false, (639949793287/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33350762451/250000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (558427/1000000)⟩, ⟨349, true, (303205210857/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27639/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨249, true, (66373441977/200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (549459/1000000)⟩, ⟨245, true, (19531679769/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (160658588641/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (38756760111/200000000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (1581460287/7812500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (314559381721/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((314559381721/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (151989418581/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((151989418581/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (168493681187/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((168493681187/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (20846446017/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((20846446017/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (136076441499/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((136076441499/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (172361/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((172361/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (10117736897/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10117736897/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (296457540291/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((296457540291/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (216649237549/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((216649237549/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (173681/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((173681/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (491169960923/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((491169960923/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (33093874703/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((33093874703/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (404584394847/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((404584394847/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (116603691927/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((116603691927/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43561446553/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43561446553/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (12585972581/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((12585972581/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (16616584769/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((16616584769/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (15225827773/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((15225827773/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (121809069949/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((121809069949/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (706709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((706709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (51883611873/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((51883611873/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (161243239889/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((161243239889/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (117738302771/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((117738302771/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (245201987959/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((245201987959/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (79802099519/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((79802099519/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (639949793287/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((639949793287/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (33350762451/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-33350762451/250000000000))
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
    floor_seed hs (3,5,1) true (558427/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-558427/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (303205210857/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-303205210857/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (27639/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-27639/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (66373441977/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-66373441977/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (549459/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-549459/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (19531679769/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-19531679769/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (160658588641/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-160658588641/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (38756760111/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-38756760111/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (558427/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-558427/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (1581460287/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-1581460287/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(-1,[26, 369]), (1,[36, 269]), (-1,[69, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,1,7⟩
def clause : Clause := [[(-1,[38, 178]), (-1,[18, 378]), (1,[78, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [[(-1,[346, 78]), (1,[467, 38]), (-1,[367, 48]), (-1,[347, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 9 0 2 6 8
def clause : Clause := [[(-1,[26, 489]), (-1,[268, 49]), (-1,[68, 249]), (1,[28, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (1,[126, 468]), (-1,[268, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(1,[134, 478]), (-1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by simpa [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.1
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 71, 59], ⟨26, false, (76101/250000)⟩⟩, ⟨.polynomial 1, [21, 72, 49], ⟨36, false, (332837/1000000)⟩⟩, ⟨.polynomial 2, [92, 80, 90, 86, 26], ⟨13, true, (12199/100000)⟩⟩, ⟨.polynomial 3, [91, 79, 88, 81, 27], ⟨18, true, (33747/200000)⟩⟩, ⟨.polynomial 4, [88, 73, 85, 81, 21], ⟨37, true, (1023/8000)⟩⟩, ⟨.polynomial 5, [93, 67, 90, 69, 16], ⟨24, true, (216651/1000000)⟩⟩, ⟨.polynomial 5, [94, 68, 91, 70, 31], ⟨128, true, (280093/1000000)⟩⟩, ⟨.polynomial 6, [71, 66, 70, 0, 20], ⟨126, true, (5293/40000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (5293/40000)⟩, ⟨128, true, (280093/1000000)⟩, ⟨24, true, (216651/1000000)⟩, ⟨37, true, (1023/8000)⟩, ⟨18, true, (33747/200000)⟩, ⟨13, true, (12199/100000)⟩, ⟨36, false, (332837/1000000)⟩, ⟨26, false, (76101/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [98, 65, 5, 76, 29], ⟨123, true, (122271/1000000)⟩⟩, ⟨.polynomial 8, [93, 63, 91, 67, 30], ⟨358, true, (1403/12500)⟩⟩, ⟨.polynomial 9, [78, 60, 1, 63, 18], ⟨239, true, (132603/1000000)⟩⟩, ⟨.polynomial 10, [68, 58, 67, 61, 17], ⟨136, true, (22359/200000)⟩⟩, ⟨.polynomial 11, [6, 50, 91, 74, 26], ⟨48, true, (6349/40000)⟩⟩, ⟨.polynomial 12, [77, 41, 6, 52, 15], ⟨127, true, (114467/1000000)⟩⟩, ⟨.polynomial 13, [71, 48, 64, 57, 19], ⟨149, true, (118079/1000000)⟩⟩, ⟨.polynomial 14, [72, 43, 66, 54, 17], ⟨137, true, (134261/1000000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (134261/1000000)⟩, ⟨149, true, (118079/1000000)⟩, ⟨127, true, (114467/1000000)⟩, ⟨48, true, (6349/40000)⟩, ⟨136, true, (22359/200000)⟩, ⟨239, true, (132603/1000000)⟩, ⟨358, true, (1403/12500)⟩, ⟨123, true, (122271/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [103, 63, 86, 83, 14], ⟨269, true, (51971/500000)⟩⟩, ⟨.polynomial 16, [88, 0, 87, 76, 16], ⟨689, true, (58497/500000)⟩⟩, ⟨.polynomial 17, [94, 77, 89, 78, 41], ⟨568, true, (113843/1000000)⟩⟩, ⟨.polynomial 18, [101, 47, 15, 65, 23], ⟨78, true, (1677/15625)⟩⟩, ⟨.polynomial 19, [59, 96, 48, 100, 58, 97, 38], ⟨478, true, (121257/1000000)⟩⟩, ⟨.polynomial 20, [78, 92, 59, 104, 75, 95, 25], ⟨46, true, (145709/1000000)⟩⟩, ⟨.polynomial 21, [78, 2, 71, 9, 77, 93, 42], ⟨467, true, (97699/1000000)⟩⟩, ⟨.polynomial 22, [81, 110, 103, 90, 107, 86, 44], ⟨256, true, (102711/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (102711/1000000)⟩, ⟨467, true, (97699/1000000)⟩, ⟨46, true, (145709/1000000)⟩, ⟨478, true, (121257/1000000)⟩, ⟨78, true, (1677/15625)⟩, ⟨568, true, (113843/1000000)⟩, ⟨689, true, (58497/500000)⟩, ⟨269, true, (51971/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [104, 8, 66, 21, 101, 81, 29], ⟨47, true, (23649/200000)⟩⟩, ⟨.polynomial 24, [105, 75, 65, 22, 100, 82, 30], ⟨49, true, (150287/500000)⟩⟩, ⟨.polynomial 25, [85, 107, 97, 15, 111, 73, 29], ⟨26, true, (48139/500000)⟩⟩, ⟨.polynomial 26, [116, 66, 104, 91, 113, 70, 46], ⟨257, true, (233/2000)⟩⟩, ⟨.polynomial 27, [112, 67, 105, 85, 23, 71, 47], ⟨357, true, (23619/125000)⟩⟩, ⟨.polynomial 28, [0, 67, 75, 72, 19, 68, 37], ⟨578, true, (115827/1000000)⟩⟩, ⟨.polynomial 29, [76, 15, 74, 69, 75, 68, 38], ⟨789, true, (97897/1000000)⟩⟩, ⟨.polynomial 30, [4, 67, 90, 5, 102, 92, 54], ⟨469, true, (138193/1000000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (138193/1000000)⟩, ⟨789, true, (97897/1000000)⟩, ⟨578, true, (115827/1000000)⟩, ⟨357, true, (23619/125000)⟩, ⟨257, true, (233/2000)⟩, ⟨26, true, (48139/500000)⟩, ⟨49, true, (150287/500000)⟩, ⟨47, true, (23649/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [116, 62, 110, 81, 29, 65, 37], ⟨67, true, (103533/1000000)⟩⟩, ⟨.polynomial 32, [97, 104, 112, 92, 121, 70, 58], ⟨168, true, (13391/100000)⟩⟩, ⟨.polynomial 33, [102, 63, 98, 81, 25, 2, 42], ⟨269, true, (168287/1000000)⟩⟩, ⟨.polynomial 34, [119, 63, 113, 81, 32, 5, 40], ⟨78, true, (8349/50000)⟩⟩, ⟨.polynomial 35, [94, 63, 79, 81, 93, 68, 41], ⟨479, true, (521/5000)⟩⟩, ⟨.polynomial 36, [10, 108, 96], ⟨28, true, (141139/500000)⟩⟩, ⟨.polynomial 37, [13, 111, 77], ⟨14, true, (60849/200000)⟩⟩, ⟨.polynomial 38, [14, 108, 2], ⟨49, true, (63089/200000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (63089/200000)⟩, ⟨14, true, (60849/200000)⟩, ⟨28, true, (141139/500000)⟩, ⟨479, true, (521/5000)⟩, ⟨78, true, (8349/50000)⟩, ⟨269, true, (168287/1000000)⟩, ⟨168, true, (13391/100000)⟩, ⟨67, true, (103533/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨49, true, (63089/200000)⟩, ⟨14, true, (60849/200000)⟩, ⟨28, true, (141139/500000)⟩, ⟨78, true, (8349/50000)⟩, ⟨269, true, (168287/1000000)⟩, ⟨168, true, (13391/100000)⟩, ⟨67, true, (103533/1000000)⟩, ⟨789, true, (97897/1000000)⟩, ⟨578, true, (115827/1000000)⟩, ⟨357, true, (23619/125000)⟩, ⟨257, true, (233/2000)⟩, ⟨26, true, (48139/500000)⟩, ⟨47, true, (23649/200000)⟩, ⟨256, true, (102711/1000000)⟩, ⟨467, true, (97699/1000000)⟩, ⟨46, true, (145709/1000000)⟩, ⟨478, true, (121257/1000000)⟩, ⟨568, true, (113843/1000000)⟩, ⟨689, true, (58497/500000)⟩, ⟨137, true, (134261/1000000)⟩, ⟨149, true, (118079/1000000)⟩, ⟨127, true, (114467/1000000)⟩, ⟨136, true, (22359/200000)⟩, ⟨126, true, (5293/40000)⟩, ⟨24, true, (216651/1000000)⟩, ⟨189, false, (314559381721/500000000000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨138, false, (136076441499/200000000000)⟩, ⟨135, false, (172361/200000)⟩, ⟨348, false, (296457540291/1000000000000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨129, false, (491169960923/1000000000000)⟩, ⟨128, false, (33093874703/40000000000)⟩, ⟨125, false, (404584394847/500000000000)⟩, ⟨248, false, (116603691927/200000000000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨89, false, (16616584769/20000000000)⟩, ⟨59, false, (15225827773/25000000000)⟩, ⟨15, false, (121809069949/200000000000)⟩, ⟨14, false, (706709/1000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨29, false, (117738302771/250000000000)⟩, ⟨28, false, (245201987959/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33350762451/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (558427/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27639/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (66373441977/200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (549459/1000000)⟩, ⟨245, true, (19531679769/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (160658588641/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (38756760111/200000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 28, 32, 34, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 71, 74, 75, 77, 79, 80, 81, 83, 85, 87, 88, 89, 92, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 118, 120, 122, 123, 124, 128, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [6, 76, 47], ⟨69, true, (289533/1000000)⟩⟩, ⟨.polynomial 40, [4, 77, 8], ⟨89, true, (357877/1000000)⟩⟩, ⟨.polynomial 41, [15, 69, 19], ⟨258, true, (154777/500000)⟩⟩, ⟨.polynomial 42, [26, 70, 8], ⟨128, true, (71847/200000)⟩⟩, ⟨.polynomial 43, [71, 8, 22], ⟨289, true, (378281/1000000)⟩⟩, ⟨.polynomial 44, [37, 24, 59], ⟨347, false, (79917/125000)⟩⟩, ⟨.polynomial 45, [70, 67, 20], ⟨347, true, (283699/1000000)⟩⟩, ⟨.polynomial 46, [29, 67, 12], ⟨138, true, (67741/200000)⟩⟩]
def state5 : List Endpoint := [⟨138, true, (67741/200000)⟩, ⟨347, true, (283699/1000000)⟩, ⟨347, false, (79917/125000)⟩, ⟨289, true, (378281/1000000)⟩, ⟨128, true, (71847/200000)⟩, ⟨258, true, (154777/500000)⟩, ⟨89, true, (357877/1000000)⟩, ⟨69, true, (289533/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [62, 24, 57], ⟨148, true, (307257/1000000)⟩⟩, ⟨.polynomial 48, [61, 17, 58], ⟨158, true, (301827/1000000)⟩⟩, ⟨.polynomial 49, [1, 35], ⟨489, true, (118301/1000000)⟩⟩, ⟨.polynomial 50, [86], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 51, [95], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 52, [78], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [60, 81, 91, 25, 59, 53], ⟨69, false, (24201/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [61, 82, 92, 26, 103, 50], ⟨126, false, (99183/200000)⟩⟩]
def state6 : List Endpoint := [⟨126, false, (99183/200000)⟩, ⟨69, false, (24201/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (118301/1000000)⟩, ⟨158, true, (301827/1000000)⟩, ⟨148, true, (307257/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 3,1, false⟩, [62, 83, 93, 27, 3, 4, 45], ⟨136, false, (316509/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 84, 94, 28, 101, 89, 73], ⟨456, true, (26303/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [64, 85, 95, 29, 18, 86, 7], ⟨469, true, (196187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [65, 86, 96, 30, 100, 16], ⟨568, true, (59819/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [66, 87, 97, 31, 18, 15], ⟨689, true, (34901/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 81, 98, 107, 22, 86, 12], ⟨146, true, (374647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 82, 99, 108, 101, 41, 71], ⟨167, true, (20079/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [65, 77, 102, 35, 103, 78, 74], ⟨579, true, (29369/250000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (29369/250000)⟩, ⟨167, true, (20079/200000)⟩, ⟨146, true, (374647/1000000)⟩, ⟨689, true, (34901/250000)⟩, ⟨568, true, (59819/500000)⟩, ⟨469, true, (196187/1000000)⟩, ⟨456, true, (26303/200000)⟩, ⟨136, false, (316509/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 76, 103, 106, 39, 6, 2], ⟨467, true, (21351/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [65, 1, 101, 107, 102, 5, 4], ⟨678, true, (13023/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 73, 102, 32, 110, 8, 81], ⟨457, true, (114411/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 74, 103, 33, 108, 7, 77], ⟨578, true, (132189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [66, 92, 98, 102, 38, 37, 1], ⟨567, true, (25147/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [66, 82, 96, 99, 100, 25], ⟨126, true, (2899/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [66, 82, 51, 40, 99, 86, 21], ⟨478, true, (5809/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, false⟩, [66, 36, 98, 1, 65, 56], ⟨169, false, (268037/500000)⟩⟩]
def state8 : List Endpoint := [⟨169, false, (268037/500000)⟩, ⟨478, true, (5809/40000)⟩, ⟨126, true, (2899/20000)⟩, ⟨567, true, (25147/200000)⟩, ⟨578, true, (132189/1000000)⟩, ⟨457, true, (114411/1000000)⟩, ⟨678, true, (13023/125000)⟩, ⟨467, true, (21351/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨169, false, (268037/500000)⟩, ⟨478, true, (5809/40000)⟩, ⟨567, true, (25147/200000)⟩, ⟨578, true, (132189/1000000)⟩, ⟨457, true, (114411/1000000)⟩, ⟨678, true, (13023/125000)⟩, ⟨467, true, (21351/125000)⟩, ⟨579, true, (29369/250000)⟩, ⟨167, true, (20079/200000)⟩, ⟨146, true, (374647/1000000)⟩, ⟨568, true, (59819/500000)⟩, ⟨469, true, (196187/1000000)⟩, ⟨456, true, (26303/200000)⟩, ⟨136, false, (316509/1000000)⟩, ⟨126, false, (99183/200000)⟩, ⟨69, false, (24201/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨158, true, (301827/1000000)⟩, ⟨138, true, (67741/200000)⟩, ⟨347, true, (283699/1000000)⟩, ⟨347, false, (79917/125000)⟩, ⟨69, true, (289533/1000000)⟩, ⟨14, true, (60849/200000)⟩, ⟨28, true, (141139/500000)⟩, ⟨168, true, (13391/100000)⟩, ⟨789, true, (97897/1000000)⟩, ⟨256, true, (102711/1000000)⟩, ⟨137, true, (134261/1000000)⟩, ⟨149, true, (118079/1000000)⟩, ⟨24, true, (216651/1000000)⟩, ⟨189, false, (314559381721/500000000000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨138, false, (136076441499/200000000000)⟩, ⟨135, false, (172361/200000)⟩, ⟨348, false, (296457540291/1000000000000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨129, false, (491169960923/1000000000000)⟩, ⟨128, false, (33093874703/40000000000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨14, false, (706709/1000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨28, false, (245201987959/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33350762451/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (558427/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27639/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (549459/1000000)⟩, ⟨245, true, (19531679769/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (160658588641/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (38756760111/200000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 31, 33, 34, 37, 39, 45, 51, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120, 121] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [39, 54, 29, 21, 86, 31, 85], ⟨27, true, (112157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [40, 55, 30, 22, 19, 71], ⟨127, true, (28767/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [41, 56, 31, 23, 40, 38], ⟨378, false, (273943/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [25, 9, 64, 67, 20, 27, 81], ⟨16, true, (173421/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [26, 10, 65, 68, 22, 74, 2], ⟨126, true, (55513/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [27, 11, 66, 69, 70, 34], ⟨136, true, (120481/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [3, 11, 66, 67, 92, 5, 31], ⟨26, true, (6419/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [41, 57, 8, 61, 38, 92, 32], ⟨27, true, (6809/50000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (6809/50000)⟩, ⟨26, true, (6419/50000)⟩, ⟨136, true, (120481/1000000)⟩, ⟨126, true, (55513/250000)⟩, ⟨16, true, (173421/1000000)⟩, ⟨378, false, (273943/500000)⟩, ⟨127, true, (28767/250000)⟩, ⟨27, true, (112157/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [42, 58, 9, 62, 47, 71], ⟨347, false, (307303/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [43, 59, 10, 63, 74, 29], ⟨137, true, (57/400)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [43, 60, 13, 63, 94, 27, 93], ⟨37, true, (62639/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [11, 59, 60, 19, 30, 21, 62], ⟨578, true, (133849/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [44, 39, 61, 62, 8, 88, 35], ⟨67, true, (67283/500000)⟩⟩, ⟨.polynomial 0, [6, 89, 80], ⟨28, true, (15719/50000)⟩⟩, ⟨.polynomial 53, [3, 89, 72], ⟨39, true, (99839/200000)⟩⟩, ⟨.polynomial 54, [95, 90, 22], ⟨59, true, (75869/250000)⟩⟩]
def state10 : List Endpoint := [⟨59, true, (75869/250000)⟩, ⟨39, true, (99839/200000)⟩, ⟨28, true, (15719/50000)⟩, ⟨67, true, (67283/500000)⟩, ⟨578, true, (133849/1000000)⟩, ⟨37, true, (62639/200000)⟩, ⟨137, true, (57/400)⟩, ⟨347, false, (307303/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [3, 91, 64], ⟨69, true, (160283/500000)⟩⟩, ⟨.polynomial 56, [45, 84, 27], ⟨258, true, (315349/1000000)⟩⟩, ⟨.polynomial 57, [13, 85, 44], ⟨128, true, (224481/500000)⟩⟩, ⟨.polynomial 58, [83, 80, 25], ⟨347, true, (44601/125000)⟩⟩, ⟨.polynomial 59, [84, 79, 31], ⟨349, true, (382187/1000000)⟩⟩, ⟨.polynomial 60, [15, 81, 47], ⟨138, true, (347391/1000000)⟩⟩, ⟨.polynomial 61, [12, 80, 71], ⟨139, true, (657/2000)⟩⟩, ⟨.polynomial 62, [84, 83, 28], ⟨378, true, (36273/125000)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (36273/125000)⟩, ⟨139, true, (657/2000)⟩, ⟨138, true, (347391/1000000)⟩, ⟨349, true, (382187/1000000)⟩, ⟨347, true, (44601/125000)⟩, ⟨128, true, (224481/500000)⟩, ⟨258, true, (315349/1000000)⟩, ⟨69, true, (160283/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [78, 25, 74], ⟨148, true, (13249/40000)⟩⟩, ⟨.polynomial 64, [78, 13, 75], ⟨158, true, (319849/1000000)⟩⟩, ⟨.polynomial 5, [111, 94, 12, 96, 68], ⟨24, true, (60037/250000)⟩⟩, ⟨.polynomial 9, [101, 4, 45, 6, 66], ⟨239, true, (57201/250000)⟩⟩, ⟨.polynomial 65, [94, 6, 91, 90, 67], ⟨358, true, (57663/500000)⟩⟩, ⟨.polynomial 66, [94, 90, 93, 19, 20], ⟨136, true, (7911/62500)⟩⟩, ⟨.polynomial 67, [86, 60, 85, 5, 46], ⟨489, true, (136553/1000000)⟩⟩, ⟨.polynomial 68, [87, 83, 86, 5, 47], ⟨589, true, (125473/1000000)⟩⟩]
def state12 : List Endpoint := [⟨589, true, (125473/1000000)⟩, ⟨489, true, (136553/1000000)⟩, ⟨136, true, (7911/62500)⟩, ⟨358, true, (57663/500000)⟩, ⟨239, true, (57201/250000)⟩, ⟨24, true, (60037/250000)⟩, ⟨158, true, (319849/1000000)⟩, ⟨148, true, (13249/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨589, true, (125473/1000000)⟩, ⟨489, true, (136553/1000000)⟩, ⟨136, true, (7911/62500)⟩, ⟨358, true, (57663/500000)⟩, ⟨239, true, (57201/250000)⟩, ⟨24, true, (60037/250000)⟩, ⟨148, true, (13249/40000)⟩, ⟨378, true, (36273/125000)⟩, ⟨139, true, (657/2000)⟩, ⟨138, true, (347391/1000000)⟩, ⟨349, true, (382187/1000000)⟩, ⟨347, true, (44601/125000)⟩, ⟨128, true, (224481/500000)⟩, ⟨258, true, (315349/1000000)⟩, ⟨69, true, (160283/500000)⟩, ⟨59, true, (75869/250000)⟩, ⟨39, true, (99839/200000)⟩, ⟨28, true, (15719/50000)⟩, ⟨37, true, (62639/200000)⟩, ⟨347, false, (307303/500000)⟩, ⟨27, true, (6809/50000)⟩, ⟨126, true, (55513/250000)⟩, ⟨567, true, (25147/200000)⟩, ⟨457, true, (114411/1000000)⟩, ⟨579, true, (29369/250000)⟩, ⟨167, true, (20079/200000)⟩, ⟨146, true, (374647/1000000)⟩, ⟨456, true, (26303/200000)⟩, ⟨136, false, (316509/1000000)⟩, ⟨126, false, (99183/200000)⟩, ⟨69, false, (24201/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨14, true, (60849/200000)⟩, ⟨168, true, (13391/100000)⟩, ⟨189, false, (314559381721/500000000000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨135, false, (172361/200000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨129, false, (491169960923/1000000000000)⟩, ⟨128, false, (33093874703/40000000000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨14, false, (706709/1000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨28, false, (245201987959/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33350762451/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (558427/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27639/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (549459/1000000)⟩, ⟨245, true, (19531679769/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (160658588641/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (38756760111/200000000000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 24, 27, 34, 36, 39, 40, 41, 44, 45, 46, 47, 48, 49, 50, 56, 58, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [70, 52, 12, 55, 38], ⟨127, true, (137769/1000000)⟩⟩, ⟨.polynomial 13, [67, 54, 9, 59, 41], ⟨149, true, (125741/1000000)⟩⟩, ⟨.polynomial 14, [68, 54, 11, 57, 40], ⟨137, true, (71849/500000)⟩⟩, ⟨.polynomial 69, [72, 38, 71, 29, 32], ⟨468, true, (9537/100000)⟩⟩, ⟨.polynomial 17, [83, 72, 80, 17, 53], ⟨568, true, (120737/1000000)⟩⟩, ⟨.polynomial 70, [65, 22, 19, 77, 21, 73, 47], ⟨36, true, (60729/500000)⟩⟩, ⟨.polynomial 23, [88, 3, 29, 38, 86, 72, 46], ⟨47, true, (72121/500000)⟩⟩, ⟨.polynomial 71, [78, 9, 34, 40, 76, 70, 48], ⟨256, true, (130797/1000000)⟩⟩]
def state13 : List Endpoint := [⟨256, true, (130797/1000000)⟩, ⟨47, true, (72121/500000)⟩, ⟨36, true, (60729/500000)⟩, ⟨568, true, (120737/1000000)⟩, ⟨468, true, (9537/100000)⟩, ⟨137, true, (71849/500000)⟩, ⟨149, true, (125741/1000000)⟩, ⟨127, true, (137769/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [63, 69, 60, 73, 14, 70, 36], ⟨478, true, (18997/125000)⟩⟩, ⟨.polynomial 25, [77, 25, 85, 13, 26, 69, 48], ⟨26, true, (3633/25000)⟩⟩, ⟨.polynomial 27, [93, 65, 90, 76, 28, 68, 56], ⟨357, true, (111967/500000)⟩⟩, ⟨.polynomial 28, [0, 17, 18, 69, 14, 66, 52], ⟨578, true, (142637/1000000)⟩⟩, ⟨.polynomial 31, [95, 37, 93, 74, 44, 34, 52], ⟨67, true, (67933/500000)⟩⟩, ⟨.polynomial 73, [79, 89, 47, 74, 45, 9, 61], ⟨168, true, (29631/200000)⟩⟩, ⟨.polynomial 35, [81, 65, 72, 73, 80, 38, 54], ⟨479, true, (12391/100000)⟩⟩, ⟨.polynomial 36, [5, 91, 83], ⟨28, true, (8283/25000)⟩⟩]
def state14 : List Endpoint := [⟨28, true, (8283/25000)⟩, ⟨479, true, (12391/100000)⟩, ⟨168, true, (29631/200000)⟩, ⟨67, true, (67933/500000)⟩, ⟨578, true, (142637/1000000)⟩, ⟨357, true, (111967/500000)⟩, ⟨26, true, (3633/25000)⟩, ⟨478, true, (18997/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [10, 92, 77], ⟨38, true, (153729/500000)⟩⟩, ⟨.polynomial 37, [10, 95, 72], ⟨14, true, (165121/500000)⟩⟩, ⟨.polynomial 38, [11, 93, 3], ⟨49, true, (5643/15625)⟩⟩, ⟨.polynomial 75, [88, 87, 15], ⟨248, true, (28137/100000)⟩⟩, ⟨.polynomial 41, [12, 88, 15], ⟨258, true, (172267/500000)⟩⟩, ⟨.polynomial 46, [23, 82, 7], ⟨138, true, (367731/1000000)⟩⟩, ⟨.polynomial 47, [77, 13, 74], ⟨148, true, (42247/125000)⟩⟩, ⟨.polynomial 48, [77, 11, 75], ⟨158, true, (328637/1000000)⟩⟩]
def state15 : List Endpoint := [⟨158, true, (328637/1000000)⟩, ⟨148, true, (42247/125000)⟩, ⟨138, true, (367731/1000000)⟩, ⟨258, true, (172267/500000)⟩, ⟨248, true, (28137/100000)⟩, ⟨49, true, (5643/15625)⟩, ⟨14, true, (165121/500000)⟩, ⟨38, true, (153729/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [73, 92, 100, 14, 103, 3], ⟨568, true, (126271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [72, 86, 101, 19, 7, 91, 2], ⟨146, true, (79451/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [73, 87, 102, 20, 19, 37, 17], ⟨467, true, (92077/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [74, 88, 103, 21, 8, 37, 28], ⟨469, true, (220841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [75, 89, 104, 22, 106, 25, 80], ⟨167, true, (102087/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [75, 84, 107, 22, 44, 85, 82], ⟨579, true, (120697/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [60, 80, 105, 17, 109, 5, 30], ⟨578, true, (155699/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [76, 96, 100, 104, 51, 49, 24], ⟨67, true, (163531/1000000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (163531/1000000)⟩, ⟨578, true, (155699/1000000)⟩, ⟨579, true, (120697/1000000)⟩, ⟨167, true, (102087/1000000)⟩, ⟨469, true, (220841/1000000)⟩, ⟨467, true, (92077/500000)⟩, ⟨146, true, (79451/200000)⟩, ⟨568, true, (126271/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨67, true, (163531/1000000)⟩, ⟨578, true, (155699/1000000)⟩, ⟨579, true, (120697/1000000)⟩, ⟨167, true, (102087/1000000)⟩, ⟨469, true, (220841/1000000)⟩, ⟨467, true, (92077/500000)⟩, ⟨146, true, (79451/200000)⟩, ⟨568, true, (126271/1000000)⟩, ⟨158, true, (328637/1000000)⟩, ⟨148, true, (42247/125000)⟩, ⟨138, true, (367731/1000000)⟩, ⟨248, true, (28137/100000)⟩, ⟨14, true, (165121/500000)⟩, ⟨38, true, (153729/500000)⟩, ⟨28, true, (8283/25000)⟩, ⟨168, true, (29631/200000)⟩, ⟨357, true, (111967/500000)⟩, ⟨256, true, (130797/1000000)⟩, ⟨137, true, (71849/500000)⟩, ⟨149, true, (125741/1000000)⟩, ⟨127, true, (137769/1000000)⟩, ⟨589, true, (125473/1000000)⟩, ⟨24, true, (60037/250000)⟩, ⟨347, false, (307303/500000)⟩, ⟨126, true, (55513/250000)⟩, ⟨457, true, (114411/1000000)⟩, ⟨456, true, (26303/200000)⟩, ⟨126, false, (99183/200000)⟩, ⟨69, false, (24201/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (314559381721/500000000000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨135, false, (172361/200000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨129, false, (491169960923/1000000000000)⟩, ⟨128, false, (33093874703/40000000000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨14, false, (706709/1000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨28, false, (245201987959/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33350762451/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (558427/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27639/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (549459/1000000)⟩, ⟨245, true, (19531679769/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (160658588641/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (38756760111/200000000000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 21, 24, 29, 30, 31, 32, 37, 51, 53, 55, 59, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 1,9, false⟩, [40, 15, 64, 24, 39, 32], ⟨169, false, (533699/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [24, 6, 59, 62, 32, 67, 21], ⟨126, true, (242381/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [25, 7, 60, 63, 64, 20], ⟨136, true, (126757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [39, 53, 21, 19, 63, 56, 12], ⟨478, true, (31331/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [38, 52, 0, 55, 26, 84, 18], ⟨27, true, (146189/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [39, 53, 1, 56, 67, 15], ⟨137, true, (29301/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 54, 7, 56, 85, 36, 19], ⟨37, true, (158339/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [6, 53, 54, 10, 15, 14, 28], ⟨578, true, (80507/500000)⟩⟩]
def state17 : List Endpoint := [⟨578, true, (80507/500000)⟩, ⟨37, true, (158339/500000)⟩, ⟨137, true, (29301/200000)⟩, ⟨27, true, (146189/1000000)⟩, ⟨478, true, (31331/200000)⟩, ⟨136, true, (126757/1000000)⟩, ⟨126, true, (242381/1000000)⟩, ⟨169, false, (533699/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [1, 79, 63], ⟨39, true, (251339/500000)⟩⟩, ⟨.polynomial 54, [85, 80, 11], ⟨59, true, (306697/1000000)⟩⟩, ⟨.polynomial 55, [10, 81, 56], ⟨69, true, (349531/1000000)⟩⟩, ⟨.polynomial 56, [28, 75, 18], ⟨258, true, (87517/250000)⟩⟩, ⟨.polynomial 57, [10, 76, 27], ⟨128, true, (30221/62500)⟩⟩, ⟨.polynomial 58, [74, 71, 18], ⟨347, true, (185077/500000)⟩⟩, ⟨.polynomial 59, [75, 70, 18], ⟨349, true, (406841/1000000)⟩⟩, ⟨.polynomial 60, [12, 72, 30], ⟨138, true, (45989/125000)⟩⟩]
def state18 : List Endpoint := [⟨138, true, (45989/125000)⟩, ⟨349, true, (406841/1000000)⟩, ⟨347, true, (185077/500000)⟩, ⟨128, true, (30221/62500)⟩, ⟨258, true, (87517/250000)⟩, ⟨69, true, (349531/1000000)⟩, ⟨59, true, (306697/1000000)⟩, ⟨39, true, (251339/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 61, [10, 71, 63], ⟨139, true, (66501/200000)⟩⟩, ⟨.polynomial 63, [68, 13, 65], ⟨148, true, (68531/200000)⟩⟩, ⟨.polynomial 64, [68, 10, 66], ⟨158, true, (173507/500000)⟩⟩, ⟨.polynomial 5, [99, 30, 33, 85, 59], ⟨24, true, (15729/62500)⟩⟩, ⟨.polynomial 9, [90, 3, 51, 5, 57], ⟨239, true, (238031/1000000)⟩⟩, ⟨.polynomial 66, [83, 79, 82, 15, 44], ⟨136, true, (63591/500000)⟩⟩, ⟨.polynomial 67, [75, 41, 74, 4, 51], ⟨489, true, (28471/200000)⟩⟩, ⟨.polynomial 68, [76, 72, 75, 4, 52], ⟨589, true, (133729/1000000)⟩⟩]
def state19 : List Endpoint := [⟨589, true, (133729/1000000)⟩, ⟨489, true, (28471/200000)⟩, ⟨136, true, (63591/500000)⟩, ⟨239, true, (238031/1000000)⟩, ⟨24, true, (15729/62500)⟩, ⟨158, true, (173507/500000)⟩, ⟨148, true, (68531/200000)⟩, ⟨139, true, (66501/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 12, [90, 72, 11, 75, 58], ⟨127, true, (7127/50000)⟩⟩, ⟨.polynomial 13, [87, 74, 8, 79, 61], ⟨149, true, (126361/1000000)⟩⟩, ⟨.polynomial 14, [88, 74, 10, 77, 60], ⟨137, true, (14653/100000)⟩⟩, ⟨.polynomial 69, [92, 42, 91, 33, 54], ⟨468, true, (102281/1000000)⟩⟩, ⟨.polynomial 17, [103, 92, 100, 16, 73], ⟨568, true, (127321/1000000)⟩⟩, ⟨.polynomial 76, [11, 108, 13, 107, 89, 106, 66], ⟨58, true, (66603/200000)⟩⟩, ⟨.polynomial 70, [86, 44, 19, 98, 21, 94, 68], ⟨36, true, (126747/1000000)⟩⟩, ⟨.polynomial 23, [109, 4, 56, 61, 107, 93, 67], ⟨47, true, (144879/1000000)⟩⟩]
def state20 : List Endpoint := [⟨47, true, (144879/1000000)⟩, ⟨36, true, (126747/1000000)⟩, ⟨58, true, (66603/200000)⟩, ⟨568, true, (127321/1000000)⟩, ⟨468, true, (102281/1000000)⟩, ⟨137, true, (14653/100000)⟩, ⟨149, true, (126361/1000000)⟩, ⟨127, true, (7127/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 71, [99, 10, 58, 63, 97, 91, 69], ⟨256, true, (65467/500000)⟩⟩, ⟨.polynomial 25, [97, 24, 105, 12, 47, 89, 68], ⟨26, true, (149453/1000000)⟩⟩, ⟨.polynomial 27, [113, 85, 110, 96, 27, 88, 76], ⟨357, true, (14037/62500)⟩⟩, ⟨.polynomial 73, [97, 107, 47, 92, 65, 7, 79], ⟨168, true, (30709/200000)⟩⟩, ⟨.polynomial 35, [99, 83, 90, 91, 98, 38, 72], ⟨479, true, (15813/125000)⟩⟩, ⟨.polynomial 36, [3, 109, 101], ⟨28, true, (335453/1000000)⟩⟩, ⟨.polynomial 74, [7, 110, 95], ⟨38, true, (312747/1000000)⟩⟩, ⟨.polynomial 37, [7, 113, 90], ⟨14, true, (330879/1000000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (330879/1000000)⟩, ⟨38, true, (312747/1000000)⟩, ⟨28, true, (335453/1000000)⟩, ⟨479, true, (15813/125000)⟩, ⟨168, true, (30709/200000)⟩, ⟨357, true, (14037/62500)⟩, ⟨26, true, (149453/1000000)⟩, ⟨256, true, (65467/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨14, true, (330879/1000000)⟩, ⟨38, true, (312747/1000000)⟩, ⟨28, true, (335453/1000000)⟩, ⟨479, true, (15813/125000)⟩, ⟨168, true, (30709/200000)⟩, ⟨357, true, (14037/62500)⟩, ⟨26, true, (149453/1000000)⟩, ⟨256, true, (65467/500000)⟩, ⟨47, true, (144879/1000000)⟩, ⟨36, true, (126747/1000000)⟩, ⟨58, true, (66603/200000)⟩, ⟨568, true, (127321/1000000)⟩, ⟨468, true, (102281/1000000)⟩, ⟨137, true, (14653/100000)⟩, ⟨149, true, (126361/1000000)⟩, ⟨127, true, (7127/50000)⟩, ⟨589, true, (133729/1000000)⟩, ⟨489, true, (28471/200000)⟩, ⟨136, true, (63591/500000)⟩, ⟨24, true, (15729/62500)⟩, ⟨158, true, (173507/500000)⟩, ⟨148, true, (68531/200000)⟩, ⟨349, true, (406841/1000000)⟩, ⟨347, true, (185077/500000)⟩, ⟨59, true, (306697/1000000)⟩, ⟨37, true, (158339/500000)⟩, ⟨27, true, (146189/1000000)⟩, ⟨478, true, (31331/200000)⟩, ⟨126, true, (242381/1000000)⟩, ⟨67, true, (163531/1000000)⟩, ⟨347, false, (307303/500000)⟩, ⟨457, true, (114411/1000000)⟩, ⟨456, true, (26303/200000)⟩, ⟨126, false, (99183/200000)⟩, ⟨69, false, (24201/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (314559381721/500000000000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨135, false, (172361/200000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨129, false, (491169960923/1000000000000)⟩, ⟨128, false, (33093874703/40000000000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨14, false, (706709/1000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨28, false, (245201987959/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33350762451/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (558427/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27639/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (549459/1000000)⟩, ⟨245, true, (19531679769/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (38756760111/200000000000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 30, 33, 35, 36, 38, 40, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [8, 77, 3], ⟨49, true, (364383/1000000)⟩⟩, ⟨.polynomial 75, [72, 71, 13], ⟨248, true, (288281/1000000)⟩⟩, ⟨.polynomial 41, [9, 72, 13], ⟨258, true, (70251/200000)⟩⟩, ⟨.polynomial 46, [21, 66, 7], ⟨138, true, (373727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [55, 74, 82, 10, 14, 1], ⟨568, true, (32441/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [54, 68, 83, 14, 5, 73, 26], ⟨146, true, (99711/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [55, 69, 84, 15, 14, 29, 33], ⟨467, true, (37627/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [56, 70, 85, 16, 6, 29, 24], ⟨469, true, (229561/1000000)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (229561/1000000)⟩, ⟨467, true, (37627/200000)⟩, ⟨146, true, (99711/250000)⟩, ⟨568, true, (32441/250000)⟩, ⟨138, true, (373727/1000000)⟩, ⟨258, true, (70251/200000)⟩, ⟨248, true, (288281/1000000)⟩, ⟨49, true, (364383/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [57, 71, 86, 17, 88, 21, 62], ⟨167, true, (20519/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [57, 66, 89, 17, 33, 67, 64], ⟨579, true, (121121/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [44, 62, 87, 39, 20, 5, 26], ⟨578, true, (162077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 78, 82, 86, 37, 36, 19], ⟨67, true, (170461/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, false⟩, [58, 16, 82, 40, 57, 50], ⟨169, false, (333/625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [43, 6, 77, 80, 50, 85, 28], ⟨126, true, (61471/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [44, 7, 78, 81, 82, 27], ⟨136, true, (63593/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 71, 28, 20, 81, 74, 36], ⟨478, true, (158061/1000000)⟩⟩]
def state23 : List Endpoint := [⟨478, true, (158061/1000000)⟩, ⟨136, true, (63593/500000)⟩, ⟨126, true, (61471/250000)⟩, ⟨169, false, (333/625)⟩, ⟨67, true, (170461/1000000)⟩, ⟨578, true, (162077/1000000)⟩, ⟨579, true, (121121/1000000)⟩, ⟨167, true, (20519/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [56, 70, 0, 73, 35, 101, 18], ⟨27, true, (148349/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [57, 71, 1, 74, 85, 13], ⟨137, true, (36833/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [57, 72, 7, 74, 102, 54, 19], ⟨37, true, (12693/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [6, 71, 72, 10, 39, 14, 35], ⟨578, true, (2632/15625)⟩⟩, ⟨.polynomial 53, [1, 97, 81], ⟨39, true, (20133/40000)⟩⟩, ⟨.polynomial 54, [102, 98, 11], ⟨59, true, (307121/1000000)⟩⟩, ⟨.polynomial 55, [10, 99, 74], ⟨69, true, (356461/1000000)⟩⟩, ⟨.polynomial 56, [30, 93, 18], ⟨258, true, (176849/500000)⟩⟩]
def state24 : List Endpoint := [⟨258, true, (176849/500000)⟩, ⟨69, true, (356461/1000000)⟩, ⟨59, true, (307121/1000000)⟩, ⟨39, true, (20133/40000)⟩, ⟨578, true, (2632/15625)⟩, ⟨37, true, (12693/40000)⟩, ⟨137, true, (36833/250000)⟩, ⟨27, true, (148349/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨258, true, (176849/500000)⟩, ⟨69, true, (356461/1000000)⟩, ⟨59, true, (307121/1000000)⟩, ⟨39, true, (20133/40000)⟩, ⟨578, true, (2632/15625)⟩, ⟨37, true, (12693/40000)⟩, ⟨137, true, (36833/250000)⟩, ⟨27, true, (148349/1000000)⟩, ⟨478, true, (158061/1000000)⟩, ⟨136, true, (63593/500000)⟩, ⟨126, true, (61471/250000)⟩, ⟨579, true, (121121/1000000)⟩, ⟨469, true, (229561/1000000)⟩, ⟨467, true, (37627/200000)⟩, ⟨146, true, (99711/250000)⟩, ⟨248, true, (288281/1000000)⟩, ⟨14, true, (330879/1000000)⟩, ⟨28, true, (335453/1000000)⟩, ⟨168, true, (30709/200000)⟩, ⟨58, true, (66603/200000)⟩, ⟨149, true, (126361/1000000)⟩, ⟨347, false, (307303/500000)⟩, ⟨457, true, (114411/1000000)⟩, ⟨456, true, (26303/200000)⟩, ⟨126, false, (99183/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (314559381721/500000000000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨135, false, (172361/200000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨129, false, (491169960923/1000000000000)⟩, ⟨128, false, (33093874703/40000000000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨14, false, (706709/1000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨28, false, (245201987959/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33350762451/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (558427/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27639/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (549459/1000000)⟩, ⟨245, true, (19531679769/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (38756760111/200000000000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 17, 18, 22, 24, 26, 28, 34, 38, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 57, [10, 60, 18], ⟨128, true, (492429/1000000)⟩⟩, ⟨.polynomial 58, [58, 55, 14], ⟨347, true, (74827/200000)⟩⟩, ⟨.polynomial 59, [59, 54, 14], ⟨349, true, (415561/1000000)⟩⟩, ⟨.polynomial 60, [12, 56, 21], ⟨138, true, (373731/1000000)⟩⟩, ⟨.polynomial 61, [10, 55, 47], ⟨139, true, (83333/250000)⟩⟩, ⟨.polynomial 63, [52, 13, 49], ⟨148, true, (344061/1000000)⟩⟩, ⟨.polynomial 64, [52, 10, 50], ⟨158, true, (22153/62500)⟩⟩, ⟨.polynomial 5, [82, 22, 24, 69, 43], ⟨24, true, (127593/500000)⟩⟩]
def state25 : List Endpoint := [⟨24, true, (127593/500000)⟩, ⟨158, true, (22153/62500)⟩, ⟨148, true, (344061/1000000)⟩, ⟨139, true, (83333/250000)⟩, ⟨138, true, (373731/1000000)⟩, ⟨349, true, (415561/1000000)⟩, ⟨347, true, (74827/200000)⟩, ⟨128, true, (492429/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 9, [74, 3, 35, 5, 41], ⟨239, true, (48221/200000)⟩⟩, ⟨.polynomial 66, [67, 63, 66, 15, 30], ⟨136, true, (127307/1000000)⟩⟩, ⟨.polynomial 77, [8, 4, 66, 57, 43], ⟨478, true, (158521/1000000)⟩⟩, ⟨.polynomial 67, [60, 31, 59, 5, 36], ⟨489, true, (142971/1000000)⟩⟩, ⟨.polynomial 68, [61, 57, 60, 5, 37], ⟨589, true, (135989/1000000)⟩⟩, ⟨.polynomial 12, [75, 57, 12, 60, 43], ⟨127, true, (143767/1000000)⟩⟩, ⟨.polynomial 13, [72, 59, 9, 64, 46], ⟨149, true, (126489/1000000)⟩⟩, ⟨.polynomial 14, [73, 59, 11, 62, 45], ⟨137, true, (147333/1000000)⟩⟩]
def state26 : List Endpoint := [⟨137, true, (147333/1000000)⟩, ⟨149, true, (126489/1000000)⟩, ⟨127, true, (143767/1000000)⟩, ⟨589, true, (135989/1000000)⟩, ⟨489, true, (142971/1000000)⟩, ⟨478, true, (158521/1000000)⟩, ⟨136, true, (127307/1000000)⟩, ⟨239, true, (48221/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 69, [77, 34, 76, 30, 40], ⟨468, true, (10359/100000)⟩⟩, ⟨.polynomial 17, [36, 77, 85, 17, 58], ⟨568, true, (130227/1000000)⟩⟩, ⟨.polynomial 76, [12, 92, 14, 91, 74, 90, 51], ⟨58, true, (167611/500000)⟩⟩, ⟨.polynomial 70, [71, 36, 20, 83, 22, 79, 53], ⟨36, true, (128001/1000000)⟩⟩, ⟨.polynomial 23, [93, 4, 42, 46, 91, 78, 52], ⟨47, true, (145059/1000000)⟩⟩, ⟨.polynomial 71, [84, 11, 44, 48, 82, 76, 54], ⟨256, true, (65481/500000)⟩⟩, ⟨.polynomial 25, [82, 25, 90, 13, 39, 74, 53], ⟨26, true, (37637/250000)⟩⟩, ⟨.polynomial 73, [81, 91, 39, 76, 49, 6, 63], ⟨168, true, (19259/125000)⟩⟩]
def state27 : List Endpoint := [⟨168, true, (19259/125000)⟩, ⟨26, true, (37637/250000)⟩, ⟨256, true, (65481/500000)⟩, ⟨47, true, (145059/1000000)⟩, ⟨36, true, (128001/1000000)⟩, ⟨58, true, (167611/500000)⟩, ⟨568, true, (130227/1000000)⟩, ⟨468, true, (10359/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [83, 67, 74, 75, 82, 35, 56], ⟨479, true, (63423/500000)⟩⟩, ⟨.polynomial 36, [2, 93, 85], ⟨28, true, (84137/250000)⟩⟩, ⟨.polynomial 74, [6, 94, 79], ⟨38, true, (314001/1000000)⟩⟩, ⟨.polynomial 37, [6, 97, 74], ⟨14, true, (331059/1000000)⟩⟩, ⟨.polynomial 38, [7, 95, 3], ⟨49, true, (72981/200000)⟩⟩, ⟨.polynomial 75, [90, 89, 12], ⟨248, true, (28959/100000)⟩⟩, ⟨.polynomial 41, [8, 90, 12], ⟨258, true, (354189/1000000)⟩⟩, ⟨.polynomial 46, [21, 84, 7], ⟨138, true, (374379/1000000)⟩⟩]
def state28 : List Endpoint := [⟨138, true, (374379/1000000)⟩, ⟨258, true, (354189/1000000)⟩, ⟨248, true, (28959/100000)⟩, ⟨49, true, (72981/200000)⟩, ⟨14, true, (331059/1000000)⟩, ⟨38, true, (314001/1000000)⟩, ⟨28, true, (84137/250000)⟩, ⟨479, true, (63423/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [79, 21, 76], ⟨148, true, (344521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [74, 93, 101, 10, 14, 2], ⟨568, true, (130739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [73, 87, 102, 14, 6, 92, 1], ⟨146, true, (99859/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [74, 88, 103, 15, 14, 33, 24], ⟨467, true, (189441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [75, 89, 104, 16, 7, 33, 24], ⟨469, true, (231613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [76, 90, 105, 17, 107, 21, 81], ⟨167, true, (102739/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [76, 85, 108, 17, 40, 86, 83], ⟨579, true, (121177/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [76, 96, 100, 104, 46, 44, 18], ⟨67, true, (171003/1000000)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (171003/1000000)⟩, ⟨579, true, (121177/1000000)⟩, ⟨167, true, (102739/1000000)⟩, ⟨469, true, (231613/1000000)⟩, ⟨467, true, (189441/1000000)⟩, ⟨146, true, (99859/250000)⟩, ⟨568, true, (130739/1000000)⟩, ⟨148, true, (344521/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨67, true, (171003/1000000)⟩, ⟨579, true, (121177/1000000)⟩, ⟨167, true, (102739/1000000)⟩, ⟨469, true, (231613/1000000)⟩, ⟨467, true, (189441/1000000)⟩, ⟨146, true, (99859/250000)⟩, ⟨568, true, (130739/1000000)⟩, ⟨148, true, (344521/1000000)⟩, ⟨138, true, (374379/1000000)⟩, ⟨248, true, (28959/100000)⟩, ⟨14, true, (331059/1000000)⟩, ⟨38, true, (314001/1000000)⟩, ⟨28, true, (84137/250000)⟩, ⟨168, true, (19259/125000)⟩, ⟨256, true, (65481/500000)⟩, ⟨58, true, (167611/500000)⟩, ⟨137, true, (147333/1000000)⟩, ⟨149, true, (126489/1000000)⟩, ⟨127, true, (143767/1000000)⟩, ⟨589, true, (135989/1000000)⟩, ⟨24, true, (127593/500000)⟩, ⟨158, true, (22153/62500)⟩, ⟨347, true, (74827/200000)⟩, ⟨578, true, (2632/15625)⟩, ⟨126, true, (61471/250000)⟩, ⟨347, false, (307303/500000)⟩, ⟨457, true, (114411/1000000)⟩, ⟨456, true, (26303/200000)⟩, ⟨126, false, (99183/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (314559381721/500000000000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨135, false, (172361/200000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨129, false, (491169960923/1000000000000)⟩, ⟨128, false, (33093874703/40000000000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨14, false, (706709/1000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨28, false, (245201987959/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33350762451/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (558427/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27639/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (549459/1000000)⟩, ⟨245, true, (19531679769/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (38756760111/200000000000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 18, 21, 24, 25, 26, 27, 32, 33, 38, 44, 50, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 1,9, false⟩, [40, 13, 64, 24, 39, 32], ⟨169, false, (66589/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [38, 52, 17, 23, 61, 8], ⟨478, true, (496/3125)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [27, 6, 60, 63, 33, 68, 20], ⟨126, true, (246837/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [37, 51, 1, 54, 23, 82, 15], ⟨27, true, (74493/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [38, 52, 2, 55, 66, 12], ⟨137, true, (73711/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 53, 28, 55, 83, 35, 16], ⟨37, true, (158739/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [5, 52, 53, 8, 27, 12, 25], ⟨578, true, (85403/500000)⟩⟩, ⟨.polynomial 53, [1, 78, 62], ⟨39, true, (251739/500000)⟩⟩]
def state30 : List Endpoint := [⟨39, true, (251739/500000)⟩, ⟨578, true, (85403/500000)⟩, ⟨37, true, (158739/500000)⟩, ⟨137, true, (73711/500000)⟩, ⟨27, true, (74493/500000)⟩, ⟨126, true, (246837/1000000)⟩, ⟨478, true, (496/3125)⟩, ⟨169, false, (66589/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 54, [83, 79, 9], ⟨59, true, (307177/1000000)⟩⟩, ⟨.polynomial 55, [9, 80, 55], ⟨69, true, (357003/1000000)⟩⟩, ⟨.polynomial 56, [24, 74, 16], ⟨258, true, (354701/1000000)⟩⟩, ⟨.polynomial 57, [8, 75, 24], ⟨128, true, (493909/1000000)⟩⟩, ⟨.polynomial 58, [73, 70, 16], ⟨347, true, (375441/1000000)⟩⟩, ⟨.polynomial 59, [74, 69, 16], ⟨349, true, (417613/1000000)⟩⟩, ⟨.polynomial 61, [9, 69, 61], ⟨139, true, (166711/500000)⟩⟩, ⟨.polynomial 63, [66, 13, 63], ⟨148, true, (4309/12500)⟩⟩]
def state31 : List Endpoint := [⟨148, true, (4309/12500)⟩, ⟨139, true, (166711/500000)⟩, ⟨349, true, (417613/1000000)⟩, ⟨347, true, (375441/1000000)⟩, ⟨128, true, (493909/1000000)⟩, ⟨258, true, (354701/1000000)⟩, ⟨69, true, (357003/1000000)⟩, ⟨59, true, (307177/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [66, 9, 64], ⟨158, true, (178403/500000)⟩⟩, ⟨.polynomial 5, [96, 26, 29, 83, 57], ⟨24, true, (12803/50000)⟩⟩, ⟨.polynomial 9, [88, 3, 49, 4, 55], ⟨239, true, (120897/500000)⟩⟩, ⟨.polynomial 66, [81, 77, 80, 14, 44], ⟨136, true, (3183/25000)⟩⟩, ⟨.polynomial 77, [7, 4, 80, 71, 57], ⟨478, true, (6373/40000)⟩⟩, ⟨.polynomial 67, [74, 38, 73, 5, 50], ⟨489, true, (14321/100000)⟩⟩, ⟨.polynomial 68, [75, 71, 74, 5, 51], ⟨589, true, (27341/200000)⟩⟩, ⟨.polynomial 12, [89, 71, 11, 74, 57], ⟨127, true, (143971/1000000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (143971/1000000)⟩, ⟨589, true, (27341/200000)⟩, ⟨489, true, (14321/100000)⟩, ⟨478, true, (6373/40000)⟩, ⟨136, true, (3183/25000)⟩, ⟨239, true, (120897/500000)⟩, ⟨24, true, (12803/50000)⟩, ⟨158, true, (178403/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 13, [86, 73, 9, 78, 60], ⟨149, true, (126503/1000000)⟩⟩, ⟨.polynomial 69, [90, 38, 89, 30, 53], ⟨468, true, (519/5000)⟩⟩, ⟨.polynomial 17, [41, 90, 98, 15, 71], ⟨568, true, (32709/250000)⟩⟩, ⟨.polynomial 76, [11, 105, 35, 104, 87, 103, 64], ⟨58, true, (20987/62500)⟩⟩, ⟨.polynomial 70, [84, 40, 18, 96, 20, 92, 66], ⟨36, true, (128193/1000000)⟩⟩, ⟨.polynomial 23, [106, 24, 55, 59, 104, 91, 65], ⟨47, true, (145079/1000000)⟩⟩, ⟨.polynomial 71, [97, 10, 57, 61, 95, 89, 67], ⟨256, true, (26193/200000)⟩⟩, ⟨.polynomial 25, [95, 23, 103, 12, 43, 87, 66], ⟨26, true, (75409/500000)⟩⟩]
def state33 : List Endpoint := [⟨26, true, (75409/500000)⟩, ⟨256, true, (26193/200000)⟩, ⟨47, true, (145079/1000000)⟩, ⟨36, true, (128193/1000000)⟩, ⟨58, true, (20987/62500)⟩, ⟨568, true, (32709/250000)⟩, ⟨468, true, (519/5000)⟩, ⟨149, true, (126503/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨26, true, (75409/500000)⟩, ⟨256, true, (26193/200000)⟩, ⟨47, true, (145079/1000000)⟩, ⟨36, true, (128193/1000000)⟩, ⟨58, true, (20987/62500)⟩, ⟨568, true, (32709/250000)⟩, ⟨468, true, (519/5000)⟩, ⟨149, true, (126503/1000000)⟩, ⟨127, true, (143971/1000000)⟩, ⟨589, true, (27341/200000)⟩, ⟨489, true, (14321/100000)⟩, ⟨478, true, (6373/40000)⟩, ⟨136, true, (3183/25000)⟩, ⟨24, true, (12803/50000)⟩, ⟨158, true, (178403/500000)⟩, ⟨349, true, (417613/1000000)⟩, ⟨347, true, (375441/1000000)⟩, ⟨59, true, (307177/1000000)⟩, ⟨578, true, (85403/500000)⟩, ⟨37, true, (158739/500000)⟩, ⟨137, true, (73711/500000)⟩, ⟨27, true, (74493/500000)⟩, ⟨126, true, (246837/1000000)⟩, ⟨579, true, (121177/1000000)⟩, ⟨14, true, (331059/1000000)⟩, ⟨347, false, (307303/500000)⟩, ⟨457, true, (114411/1000000)⟩, ⟨126, false, (99183/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (314559381721/500000000000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨135, false, (172361/200000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨129, false, (491169960923/1000000000000)⟩, ⟨128, false, (33093874703/40000000000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨14, false, (706709/1000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨28, false, (245201987959/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33350762451/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27639/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (549459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (38756760111/200000000000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 23, 25, 26, 27, 28, 29, 33, 42, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 73, [60, 69, 24, 56, 29, 6, 43], ⟨168, true, (30833/200000)⟩⟩, ⟨.polynomial 35, [62, 47, 54, 55, 61, 24, 36], ⟨479, true, (126891/1000000)⟩⟩, ⟨.polynomial 36, [2, 71, 64], ⟨28, true, (168409/500000)⟩⟩, ⟨.polynomial 74, [6, 72, 59], ⟨38, true, (314193/1000000)⟩⟩, ⟨.polynomial 37, [6, 75, 54], ⟨14, true, (331079/1000000)⟩⟩, ⟨.polynomial 38, [7, 73, 3], ⟨49, true, (36497/100000)⟩⟩, ⟨.polynomial 75, [69, 68, 12], ⟨248, true, (1449/5000)⟩⟩, ⟨.polynomial 41, [8, 69, 12], ⟨258, true, (354801/1000000)⟩⟩]
def state34 : List Endpoint := [⟨258, true, (354801/1000000)⟩, ⟨248, true, (1449/5000)⟩, ⟨49, true, (36497/100000)⟩, ⟨14, true, (331079/1000000)⟩, ⟨38, true, (314193/1000000)⟩, ⟨28, true, (168409/500000)⟩, ⟨479, true, (126891/1000000)⟩, ⟨168, true, (30833/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 46, [20, 64, 7], ⟨138, true, (74897/200000)⟩⟩, ⟨.polynomial 47, [59, 20, 56], ⟨148, true, (13813/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [54, 72, 79, 10, 14, 2], ⟨568, true, (130963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [53, 67, 80, 14, 6, 71, 1], ⟨146, true, (399651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 68, 81, 15, 14, 28, 23], ⟨467, true, (18989/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [55, 69, 82, 16, 7, 28, 23], ⟨469, true, (46429/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 70, 83, 17, 85, 34, 61], ⟨167, true, (51377/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 65, 86, 17, 32, 66, 63], ⟨579, true, (3787/31250)⟩⟩]
def state35 : List Endpoint := [⟨579, true, (3787/31250)⟩, ⟨167, true, (51377/500000)⟩, ⟨469, true, (46429/200000)⟩, ⟨467, true, (18989/100000)⟩, ⟨146, true, (399651/1000000)⟩, ⟨568, true, (130963/1000000)⟩, ⟨148, true, (13813/40000)⟩, ⟨138, true, (74897/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 75, 79, 82, 37, 35, 18], ⟨67, true, (85567/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, false⟩, [56, 16, 79, 39, 55, 48], ⟨169, false, (532697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [54, 68, 38, 34, 76, 8], ⟨478, true, (159587/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [44, 6, 76, 78, 49, 83, 27], ⟨126, true, (123523/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [53, 67, 1, 70, 33, 96, 17], ⟨27, true, (18643/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [54, 68, 2, 71, 81, 12], ⟨137, true, (147437/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [54, 69, 40, 71, 97, 51, 18], ⟨37, true, (158751/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [5, 68, 69, 8, 37, 12, 32], ⟨578, true, (171499/1000000)⟩⟩]
def state36 : List Endpoint := [⟨578, true, (171499/1000000)⟩, ⟨37, true, (158751/500000)⟩, ⟨137, true, (147437/1000000)⟩, ⟨27, true, (18643/125000)⟩, ⟨126, true, (123523/500000)⟩, ⟨478, true, (159587/1000000)⟩, ⟨169, false, (532697/1000000)⟩, ⟨67, true, (85567/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 53, [1, 92, 78], ⟨39, true, (251751/500000)⟩⟩, ⟨.polynomial 54, [97, 93, 9], ⟨59, true, (19199/62500)⟩⟩, ⟨.polynomial 55, [9, 94, 71], ⟨69, true, (178567/500000)⟩⟩, ⟨.polynomial 56, [28, 89, 16], ⟨258, true, (22183/62500)⟩⟩, ⟨.polynomial 58, [87, 85, 15], ⟨347, true, (37589/100000)⟩⟩, ⟨.polynomial 59, [88, 84, 15], ⟨349, true, (83629/200000)⟩⟩, ⟨.polynomial 61, [8, 84, 76], ⟨139, true, (333437/1000000)⟩⟩, ⟨.polynomial 63, [81, 12, 78], ⟨148, true, (345587/1000000)⟩⟩]
def state37 : List Endpoint := [⟨148, true, (345587/1000000)⟩, ⟨139, true, (333437/1000000)⟩, ⟨349, true, (83629/200000)⟩, ⟨347, true, (37589/100000)⟩, ⟨258, true, (22183/62500)⟩, ⟨69, true, (178567/500000)⟩, ⟨59, true, (19199/62500)⟩, ⟨39, true, (251751/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨148, true, (345587/1000000)⟩, ⟨139, true, (333437/1000000)⟩, ⟨349, true, (83629/200000)⟩, ⟨347, true, (37589/100000)⟩, ⟨258, true, (22183/62500)⟩, ⟨69, true, (178567/500000)⟩, ⟨59, true, (19199/62500)⟩, ⟨39, true, (251751/500000)⟩, ⟨578, true, (171499/1000000)⟩, ⟨37, true, (158751/500000)⟩, ⟨137, true, (147437/1000000)⟩, ⟨27, true, (18643/125000)⟩, ⟨126, true, (123523/500000)⟩, ⟨579, true, (3787/31250)⟩, ⟨146, true, (399651/1000000)⟩, ⟨138, true, (74897/200000)⟩, ⟨248, true, (1449/5000)⟩, ⟨14, true, (331079/1000000)⟩, ⟨28, true, (168409/500000)⟩, ⟨168, true, (30833/200000)⟩, ⟨256, true, (26193/200000)⟩, ⟨58, true, (20987/62500)⟩, ⟨149, true, (126503/1000000)⟩, ⟨347, false, (307303/500000)⟩, ⟨457, true, (114411/1000000)⟩, ⟨126, false, (99183/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (314559381721/500000000000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨135, false, (172361/200000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨129, false, (491169960923/1000000000000)⟩, ⟨128, false, (33093874703/40000000000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨14, false, (706709/1000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨28, false, (245201987959/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33350762451/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27639/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (549459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (38756760111/200000000000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 20, 23, 25, 27, 29, 31, 33, 36, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [47, 8, 45], ⟨158, true, (357499/1000000)⟩⟩, ⟨.polynomial 5, [75, 17, 19, 63, 38], ⟨24, true, (256263/1000000)⟩⟩, ⟨.polynomial 9, [67, 3, 30, 4, 36], ⟨239, true, (241971/1000000)⟩⟩, ⟨.polynomial 66, [61, 58, 60, 13, 26], ⟨136, true, (127323/1000000)⟩⟩, ⟨.polynomial 77, [7, 4, 60, 52, 38], ⟨478, true, (3997/25000)⟩⟩, ⟨.polynomial 67, [55, 27, 54, 5, 31], ⟨489, true, (71739/500000)⟩⟩, ⟨.polynomial 68, [56, 52, 55, 5, 32], ⟨589, true, (34229/250000)⟩⟩, ⟨.polynomial 13, [65, 53, 8, 58, 40], ⟨149, true, (63253/500000)⟩⟩]
def state38 : List Endpoint := [⟨149, true, (63253/500000)⟩, ⟨589, true, (34229/250000)⟩, ⟨489, true, (71739/500000)⟩, ⟨478, true, (3997/25000)⟩, ⟨136, true, (127323/1000000)⟩, ⟨239, true, (241971/1000000)⟩, ⟨24, true, (256263/1000000)⟩, ⟨158, true, (357499/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 69, [69, 27, 68, 22, 33], ⟨468, true, (51929/500000)⟩⟩, ⟨.polynomial 17, [30, 69, 76, 13, 51], ⟨568, true, (130987/1000000)⟩⟩, ⟨.polynomial 76, [10, 83, 25, 82, 66, 81, 44], ⟨58, true, (168187/500000)⟩⟩, ⟨.polynomial 70, [64, 29, 16, 74, 18, 71, 46], ⟨36, true, (64119/500000)⟩⟩, ⟨.polynomial 23, [84, 22, 36, 39, 82, 70, 45], ⟨47, true, (145083/1000000)⟩⟩, ⟨.polynomial 25, [73, 20, 80, 10, 31, 66, 45], ⟨26, true, (37721/250000)⟩⟩, ⟨.polynomial 73, [72, 81, 31, 68, 41, 5, 55], ⟨168, true, (154187/1000000)⟩⟩, ⟨.polynomial 35, [74, 59, 66, 67, 73, 28, 48], ⟨479, true, (7931/62500)⟩⟩]
def state39 : List Endpoint := [⟨479, true, (7931/62500)⟩, ⟨168, true, (154187/1000000)⟩, ⟨26, true, (37721/250000)⟩, ⟨47, true, (145083/1000000)⟩, ⟨36, true, (64119/500000)⟩, ⟨58, true, (168187/500000)⟩, ⟨568, true, (130987/1000000)⟩, ⟨468, true, (51929/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 36, [2, 83, 76], ⟨28, true, (84221/250000)⟩⟩, ⟨.polynomial 74, [5, 84, 71], ⟨38, true, (157119/500000)⟩⟩, ⟨.polynomial 37, [5, 87, 66], ⟨14, true, (331083/1000000)⟩⟩, ⟨.polynomial 38, [6, 85, 3], ⟨49, true, (364979/1000000)⟩⟩, ⟨.polynomial 75, [81, 80, 11], ⟨248, true, (144929/500000)⟩⟩, ⟨.polynomial 41, [41, 81, 11], ⟨258, true, (44369/125000)⟩⟩, ⟨.polynomial 46, [18, 76, 7], ⟨138, true, (37451/100000)⟩⟩, ⟨.polynomial 47, [71, 18, 68], ⟨148, true, (8647/25000)⟩⟩]
def state40 : List Endpoint := [⟨148, true, (8647/25000)⟩, ⟨138, true, (37451/100000)⟩, ⟨258, true, (44369/125000)⟩, ⟨248, true, (144929/500000)⟩, ⟨49, true, (364979/1000000)⟩, ⟨14, true, (331083/1000000)⟩, ⟨38, true, (157119/500000)⟩, ⟨28, true, (84221/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [66, 84, 91, 10, 13, 2], ⟨568, true, (65551/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 79, 92, 13, 6, 83, 1], ⟨146, true, (24987/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [66, 80, 93, 14, 13, 29, 21], ⟨467, true, (190111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [67, 81, 94, 15, 7, 29, 21], ⟨469, true, (116207/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 82, 95, 16, 97, 38, 73], ⟨167, true, (102757/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [68, 77, 98, 16, 35, 78, 75], ⟨579, true, (24237/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [68, 87, 91, 94, 41, 39, 17], ⟨67, true, (171163/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, false⟩, [68, 16, 91, 43, 67, 60], ⟨169, false, (532693/1000000)⟩⟩]
def state41 : List Endpoint := [⟨169, false, (532693/1000000)⟩, ⟨67, true, (171163/1000000)⟩, ⟨579, true, (24237/200000)⟩, ⟨167, true, (102757/1000000)⟩, ⟨469, true, (116207/500000)⟩, ⟨467, true, (190111/1000000)⟩, ⟨146, true, (24987/62500)⟩, ⟨568, true, (65551/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨169, false, (532693/1000000)⟩, ⟨67, true, (171163/1000000)⟩, ⟨579, true, (24237/200000)⟩, ⟨167, true, (102757/1000000)⟩, ⟨469, true, (116207/500000)⟩, ⟨467, true, (190111/1000000)⟩, ⟨146, true, (24987/62500)⟩, ⟨568, true, (65551/500000)⟩, ⟨148, true, (8647/25000)⟩, ⟨138, true, (37451/100000)⟩, ⟨248, true, (144929/500000)⟩, ⟨14, true, (331083/1000000)⟩, ⟨38, true, (157119/500000)⟩, ⟨28, true, (84221/250000)⟩, ⟨168, true, (154187/1000000)⟩, ⟨149, true, (63253/500000)⟩, ⟨589, true, (34229/250000)⟩, ⟨136, true, (127323/1000000)⟩, ⟨24, true, (256263/1000000)⟩, ⟨158, true, (357499/1000000)⟩, ⟨347, true, (37589/100000)⟩, ⟨578, true, (171499/1000000)⟩, ⟨137, true, (147437/1000000)⟩, ⟨347, false, (307303/500000)⟩, ⟨457, true, (114411/1000000)⟩, ⟨126, false, (99183/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨135, false, (172361/200000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨128, false, (33093874703/40000000000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33350762451/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27639/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (549459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (38756760111/200000000000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 24, 25, 28, 30, 31, 35, 40, 42, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [33, 44, 22, 20, 52, 8], ⟨478, true, (160007/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [31, 42, 0, 45, 19, 70, 14], ⟨27, true, (149181/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [32, 43, 1, 46, 56, 11], ⟨137, true, (1843/12500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [32, 44, 24, 46, 71, 30, 15], ⟨37, true, (317507/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [4, 43, 44, 7, 23, 11, 20], ⟨578, true, (42937/250000)⟩⟩, ⟨.polynomial 53, [1, 67, 53], ⟨39, true, (503507/1000000)⟩⟩, ⟨.polynomial 54, [72, 68, 8], ⟨59, true, (61437/200000)⟩⟩, ⟨.polynomial 55, [8, 69, 46], ⟨69, true, (357163/1000000)⟩⟩]
def state42 : List Endpoint := [⟨69, true, (357163/1000000)⟩, ⟨59, true, (61437/200000)⟩, ⟨39, true, (503507/1000000)⟩, ⟨578, true, (42937/250000)⟩, ⟨37, true, (317507/1000000)⟩, ⟨137, true, (1843/12500)⟩, ⟨27, true, (149181/1000000)⟩, ⟨478, true, (160007/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 58, [61, 59, 13], ⟨347, true, (376111/1000000)⟩⟩, ⟨.polynomial 59, [62, 58, 13], ⟨349, true, (209207/500000)⟩⟩, ⟨.polynomial 61, [7, 58, 50], ⟨139, true, (1042/3125)⟩⟩, ⟨.polynomial 63, [55, 10, 52], ⟨148, true, (346007/1000000)⟩⟩, ⟨.polynomial 5, [81, 22, 25, 70, 47], ⟨24, true, (128157/500000)⟩⟩, ⟨.polynomial 9, [74, 2, 41, 3, 46], ⟨239, true, (121029/500000)⟩⟩, ⟨.polynomial 77, [5, 2, 66, 58, 47], ⟨478, true, (3203/20000)⟩⟩, ⟨.polynomial 67, [61, 30, 60, 3, 41], ⟨489, true, (71803/500000)⟩⟩]
def state43 : List Endpoint := [⟨489, true, (71803/500000)⟩, ⟨478, true, (3203/20000)⟩, ⟨239, true, (121029/500000)⟩, ⟨24, true, (128157/500000)⟩, ⟨148, true, (346007/1000000)⟩, ⟨139, true, (1042/3125)⟩, ⟨349, true, (209207/500000)⟩, ⟨347, true, (376111/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 69, [73, 30, 72, 22, 41], ⟨468, true, (6493/62500)⟩⟩, ⟨.polynomial 70, [66, 30, 9, 76, 11, 73, 51], ⟨36, true, (128249/1000000)⟩⟩, ⟨.polynomial 23, [85, 15, 42, 45, 84, 72, 50], ⟨47, true, (36271/250000)⟩⟩, ⟨.polynomial 25, [75, 13, 82, 5, 32, 68, 50], ⟨26, true, (75453/500000)⟩⟩, ⟨.polynomial 73, [74, 83, 31, 70, 47, 3, 58], ⟨168, true, (77099/500000)⟩⟩, ⟨.polynomial 35, [76, 61, 68, 69, 75, 23, 53], ⟨479, true, (126897/1000000)⟩⟩, ⟨.polynomial 36, [2, 85, 78], ⟨28, true, (168453/500000)⟩⟩, ⟨.polynomial 74, [5, 86, 73], ⟨38, true, (314249/1000000)⟩⟩]
def state44 : List Endpoint := [⟨38, true, (314249/1000000)⟩, ⟨28, true, (168453/500000)⟩, ⟨479, true, (126897/1000000)⟩, ⟨168, true, (77099/500000)⟩, ⟨26, true, (75453/500000)⟩, ⟨47, true, (36271/250000)⟩, ⟨36, true, (128249/1000000)⟩, ⟨468, true, (6493/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨38, true, (314249/1000000)⟩, ⟨28, true, (168453/500000)⟩, ⟨479, true, (126897/1000000)⟩, ⟨168, true, (77099/500000)⟩, ⟨47, true, (36271/250000)⟩, ⟨36, true, (128249/1000000)⟩, ⟨489, true, (71803/500000)⟩, ⟨478, true, (3203/20000)⟩, ⟨24, true, (128157/500000)⟩, ⟨349, true, (209207/500000)⟩, ⟨347, true, (376111/1000000)⟩, ⟨59, true, (61437/200000)⟩, ⟨578, true, (42937/250000)⟩, ⟨37, true, (317507/1000000)⟩, ⟨137, true, (1843/12500)⟩, ⟨27, true, (149181/1000000)⟩, ⟨149, true, (63253/500000)⟩, ⟨136, true, (127323/1000000)⟩, ⟨347, false, (307303/500000)⟩, ⟨126, false, (99183/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨158, false, (151989418581/200000000000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (558427/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 5, 6, 8, 9, 11, 14, 15, 17, 19, 20, 21, 22, 39, 41, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 37, [4, 54, 36], ⟨14, true, (82771/250000)⟩⟩, ⟨.polynomial 38, [5, 52, 3], ⟨49, true, (364981/1000000)⟩⟩, ⟨.polynomial 46, [19, 43, 5], ⟨138, true, (374521/1000000)⟩⟩, ⟨.polynomial 47, [39, 10, 36], ⟨148, true, (6923/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [33, 45, 56, 9, 3, 49, 0], ⟨146, true, (399859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [34, 46, 57, 10, 9, 15, 12], ⟨467, true, (190219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [35, 47, 58, 11, 4, 15, 12], ⟨469, true, (46509/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [35, 51, 54, 56, 22, 20, 11], ⟨67, true, (17117/100000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (17117/100000)⟩, ⟨469, true, (46509/200000)⟩, ⟨467, true, (190219/1000000)⟩, ⟨146, true, (399859/1000000)⟩, ⟨148, true, (6923/20000)⟩, ⟨138, true, (374521/1000000)⟩, ⟨49, true, (364981/1000000)⟩, ⟨14, true, (82771/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [34, 44, 22, 18, 51, 4], ⟨478, true, (40053/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [33, 42, 0, 45, 17, 66, 10], ⟨27, true, (149191/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [34, 43, 1, 46, 55, 7], ⟨137, true, (73721/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [34, 44, 23, 46, 67, 32, 11], ⟨37, true, (317509/1000000)⟩⟩, ⟨.polynomial 53, [0, 63, 51], ⟨39, true, (503509/1000000)⟩⟩, ⟨.polynomial 55, [5, 64, 44], ⟨69, true, (35717/100000)⟩⟩, ⟨.polynomial 58, [58, 56, 8], ⟨347, true, (376219/1000000)⟩⟩, ⟨.polynomial 59, [59, 55, 8], ⟨349, true, (83709/200000)⟩⟩]
def state46 : List Endpoint := [⟨349, true, (83709/200000)⟩, ⟨347, true, (376219/1000000)⟩, ⟨69, true, (35717/100000)⟩, ⟨39, true, (503509/1000000)⟩, ⟨37, true, (317509/1000000)⟩, ⟨137, true, (73721/500000)⟩, ⟨27, true, (149191/1000000)⟩, ⟨478, true, (40053/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 61, [5, 55, 48], ⟨139, true, (166721/500000)⟩⟩, ⟨.polynomial 63, [53, 8, 50], ⟨148, true, (86553/250000)⟩⟩, ⟨.polynomial 9, [68, 1, 40, 2, 44], ⟨239, true, (242101/1000000)⟩⟩, ⟨.polynomial 66, [64, 61, 63, 8, 37], ⟨136, true, (31831/250000)⟩⟩, ⟨.polynomial 77, [5, 2, 63, 56, 46], ⟨478, true, (80141/500000)⟩⟩, ⟨.polynomial 67, [59, 37, 58, 3, 41], ⟨489, true, (143669/1000000)⟩⟩, ⟨.polynomial 69, [69, 25, 68, 17, 41], ⟨468, true, (103903/1000000)⟩⟩, ⟨.polynomial 70, [63, 24, 9, 71, 10, 69, 50], ⟨36, true, (32063/250000)⟩⟩]
def state47 : List Endpoint := [⟨36, true, (32063/250000)⟩, ⟨468, true, (103903/1000000)⟩, ⟨489, true, (143669/1000000)⟩, ⟨478, true, (80141/500000)⟩, ⟨136, true, (31831/250000)⟩, ⟨239, true, (242101/1000000)⟩, ⟨148, true, (86553/250000)⟩, ⟨139, true, (166721/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 25, [70, 11, 76, 5, 25, 64, 49], ⟨26, true, (30183/200000)⟩⟩, ⟨.polynomial 73, [70, 77, 24, 66, 46, 2, 55], ⟨168, true, (154203/1000000)⟩⟩, ⟨.polynomial 36, [1, 78, 72], ⟨28, true, (67383/200000)⟩⟩, ⟨.polynomial 46, [7, 68, 1], ⟨138, true, (374527/1000000)⟩⟩, ⟨.polynomial 47, [64, 7, 61], ⟨148, true, (173141/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [58, 70, 81, 5, 28, 74, 0], ⟨146, true, (99973/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [59, 71, 82, 6, 34, 15, 9], ⟨467, true, (190271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [60, 72, 83, 7, 29, 15, 9], ⟨469, true, (232609/1000000)⟩⟩]
def state48 : List Endpoint := [⟨469, true, (232609/1000000)⟩, ⟨467, true, (190271/1000000)⟩, ⟨146, true, (99973/250000)⟩, ⟨148, true, (173141/500000)⟩, ⟨138, true, (374527/1000000)⟩, ⟨28, true, (67383/200000)⟩, ⟨168, true, (154203/1000000)⟩, ⟨26, true, (30183/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨469, true, (232609/1000000)⟩, ⟨467, true, (190271/1000000)⟩, ⟨146, true, (99973/250000)⟩, ⟨148, true, (173141/500000)⟩, ⟨138, true, (374527/1000000)⟩, ⟨28, true, (67383/200000)⟩, ⟨168, true, (154203/1000000)⟩, ⟨347, true, (376219/1000000)⟩, ⟨39, true, (503509/1000000)⟩, ⟨37, true, (317509/1000000)⟩, ⟨137, true, (73721/500000)⟩, ⟨27, true, (149191/1000000)⟩, ⟨49, true, (364981/1000000)⟩, ⟨14, true, (82771/250000)⟩, ⟨47, true, (36271/250000)⟩, ⟨59, true, (61437/200000)⟩, ⟨149, true, (63253/500000)⟩, ⟨126, false, (99183/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨148, false, (168493681187/250000000000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨289, false, (173681/200000)⟩, ⟨234, false, (12585972581/20000000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨34, false, (161243239889/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 17, 19, 20, 21, 22, 30, 31, 36, 43, 48, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [25, 40, 43, 45, 11, 9, 14], ⟨67, true, (42793/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [24, 33, 11, 8, 40, 4], ⟨478, true, (160313/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [23, 32, 0, 34, 43, 6], ⟨137, true, (147443/1000000)⟩⟩, ⟨.polynomial 55, [2, 50, 31], ⟨69, true, (89293/250000)⟩⟩, ⟨.polynomial 58, [44, 42, 5], ⟨347, true, (376271/1000000)⟩⟩, ⟨.polynomial 59, [45, 41, 5], ⟨349, true, (418609/1000000)⟩⟩, ⟨.polynomial 61, [3, 41, 35], ⟨139, true, (333443/1000000)⟩⟩, ⟨.polynomial 63, [39, 5, 37], ⟨148, true, (346313/1000000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (346313/1000000)⟩, ⟨139, true, (333443/1000000)⟩, ⟨349, true, (418609/1000000)⟩, ⟨347, true, (376271/1000000)⟩, ⟨69, true, (89293/250000)⟩, ⟨137, true, (147443/1000000)⟩, ⟨478, true, (160313/1000000)⟩, ⟨67, true, (42793/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 9, [54, 1, 28, 2, 31], ⟨239, true, (121061/500000)⟩⟩, ⟨.polynomial 77, [4, 1, 48, 41, 32], ⟨478, true, (160347/1000000)⟩⟩, ⟨.polynomial 67, [44, 26, 43, 2, 28], ⟨489, true, (143699/1000000)⟩⟩, ⟨.polynomial 69, [54, 17, 53, 13, 28], ⟨468, true, (10391/100000)⟩⟩, ⟨.polynomial 70, [48, 17, 8, 56, 20, 54, 36], ⟨36, true, (64127/500000)⟩⟩, ⟨.polynomial 25, [55, 21, 61, 4, 18, 49, 35], ⟨26, true, (3773/25000)⟩⟩, ⟨.polynomial 73, [55, 62, 27, 51, 33, 2, 41], ⟨168, true, (77103/500000)⟩⟩, ⟨.polynomial 36, [1, 63, 57], ⟨28, true, (8423/25000)⟩⟩]
def state50 : List Endpoint := [⟨28, true, (8423/25000)⟩, ⟨168, true, (77103/500000)⟩, ⟨26, true, (3773/25000)⟩, ⟨36, true, (64127/500000)⟩, ⟨468, true, (10391/100000)⟩, ⟨489, true, (143699/1000000)⟩, ⟨478, true, (160347/1000000)⟩, ⟨239, true, (121061/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨28, true, (8423/25000)⟩, ⟨168, true, (77103/500000)⟩, ⟨36, true, (64127/500000)⟩, ⟨489, true, (143699/1000000)⟩, ⟨478, true, (160347/1000000)⟩, ⟨139, true, (333443/1000000)⟩, ⟨349, true, (418609/1000000)⟩, ⟨347, true, (376271/1000000)⟩, ⟨137, true, (147443/1000000)⟩, ⟨39, true, (503509/1000000)⟩, ⟨49, true, (364981/1000000)⟩, ⟨14, true, (82771/250000)⟩, ⟨47, true, (36271/250000)⟩, ⟨59, true, (61437/200000)⟩, ⟨126, false, (99183/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨389, false, (20846446017/31250000000)⟩, ⟨134, false, (216649237549/250000000000)⟩, ⟨38, false, (51883611873/100000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 3, 5, 6, 9, 10, 11, 13, 24, 28, 29, 30, 31, 33, 36, 38, 39, 42, 46, 47, 48, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 74, [2, 32, 23], ⟨38, true, (157127/500000)⟩⟩, ⟨.polynomial 47, [22, 5, 20], ⟨148, true, (346347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [20, 25, 34, 4, 13, 29, 0], ⟨146, true, (99977/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [21, 26, 35, 5, 15, 10, 7], ⟨467, true, (23787/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [22, 27, 36, 6, 14, 10, 7], ⟨469, true, (727/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [22, 26, 13, 12, 30, 3], ⟨478, true, (80181/500000)⟩⟩, ⟨.polynomial 58, [32, 30, 2], ⟨347, true, (47037/125000)⟩⟩, ⟨.polynomial 59, [33, 29, 2], ⟨349, true, (5233/12500)⟩⟩]
def state51 : List Endpoint := [⟨349, true, (5233/12500)⟩, ⟨347, true, (47037/125000)⟩, ⟨478, true, (80181/500000)⟩, ⟨469, true, (727/3125)⟩, ⟨467, true, (23787/125000)⟩, ⟨146, true, (99977/250000)⟩, ⟨148, true, (346347/1000000)⟩, ⟨38, true, (157127/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 63, [29, 2, 27], ⟨148, true, (173181/500000)⟩⟩, ⟨.polynomial 9, [39, 14, 24, 1, 26], ⟨239, true, (60533/250000)⟩⟩, ⟨.polynomial 77, [3, 1, 35, 31, 27], ⟨478, true, (80189/500000)⟩⟩, ⟨.polynomial 69, [40, 12, 39, 8, 25], ⟨468, true, (51957/500000)⟩⟩, ⟨.polynomial 25, [40, 21, 44, 2, 12, 34, 28], ⟨26, true, (75461/500000)⟩⟩, ⟨.polynomial 36, [0, 45, 41], ⟨28, true, (168461/500000)⟩⟩, ⟨.polynomial 75, [43, 42, 2], ⟨248, true, (144957/500000)⟩⟩, ⟨.polynomial 47, [36, 4, 34], ⟨148, true, (173189/500000)⟩⟩]
def state52 : List Endpoint := [⟨148, true, (173189/500000)⟩, ⟨248, true, (144957/500000)⟩, ⟨28, true, (168461/500000)⟩, ⟨26, true, (75461/500000)⟩, ⟨468, true, (51957/500000)⟩, ⟨478, true, (80189/500000)⟩, ⟨239, true, (60533/250000)⟩, ⟨148, true, (173181/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-168461/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-157127/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-61437/200000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-144957/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-173189/500000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor28 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (168461/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((168461/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (157127/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((157127/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (61437/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((61437/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (144957/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((144957/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (173189/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((173189/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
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
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((97471/500000),(56857/125000)), ((137641/1000000),(220163/500000)), ((115969/200000),(171261/200000)), ((564417/1000000),(171261/200000)), ((115969/200000),(171261/200000)), ((564417/1000000),(54413/62500)), ((464573/1000000),(408511/500000)), ((174269/1000000),(205249/500000)), ((79761/500000),(503321/1000000)), ((113719/250000),(775779/1000000)), ((78951/100000),1), ((210531/1000000),(514149/1000000)), ((137641/1000000),(119041/250000)), ((374543/500000),1)]

def box0 : Box := [((7251/40000),(114889/250000)), ((134513/1000000),(448463/1000000)), ((558427/1000000),(214903/250000)), ((549459/1000000),(172361/200000)), ((558427/1000000),(172361/200000)), ((549459/1000000),(872657/1000000)), ((455297/1000000),(8253/10000)), ((34051/200000),(218609/500000)), ((39043/250000),(104511/200000)), ((449653/1000000),(389227/500000)), ((384243/500000),1), ((199357/1000000),(526833/1000000)), ((134513/1000000),(243303/500000)), ((23287/31250),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(7251/40000)⟩, ⟨1,1,true,(134513/1000000)⟩, ⟨2,11,true,(199357/1000000)⟩, ⟨3,12,false,(243303/500000)⟩, ⟨4,12,true,(134513/1000000)⟩, ⟨5,11,false,(526833/1000000)⟩, ⟨6,2,false,(214903/250000)⟩, ⟨6,10,true,(384243/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((7251/40000),(114889/250000)), ((134513/1000000),(448463/1000000)), ((558427/1000000),(214903/250000)), ((552727/1000000),(172361/200000)), ((558427/1000000),(172361/200000)), ((549459/1000000),(872129/1000000)), ((455297/1000000),(411461/500000)), ((34051/200000),(420771/1000000)), ((39421/250000),(20561/40000)), ((449653/1000000),(777517/1000000)), ((384243/500000),1), ((199357/1000000),(25897/50000)), ((134513/1000000),(243303/500000)), ((23287/31250),1)]
def cutGroup1 : List Cut := [⟨7,3,true,(552727/1000000)⟩, ⟨8,11,false,(25897/50000)⟩, ⟨9,5,false,(872129/1000000)⟩, ⟨10,6,false,(411461/500000)⟩, ⟨11,9,false,(777517/1000000)⟩, ⟨12,8,false,(20561/40000)⟩, ⟨13,7,false,(420771/1000000)⟩, ⟨14,8,true,(39421/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((7251/40000),(18303/40000)), ((134691/1000000),(448463/1000000)), ((558427/1000000),(214903/250000)), ((552727/1000000),(214903/250000)), ((558427/1000000),(214903/250000)), ((552727/1000000),(435871/500000)), ((455297/1000000),(411461/500000)), ((171089/1000000),(420771/1000000)), ((39421/250000),(20561/40000)), ((449653/1000000),(777517/1000000)), ((384243/500000),1), ((199357/1000000),(25897/50000)), ((134691/1000000),(243303/500000)), ((23287/31250),1)]
def cutGroup2 : List Cut := [⟨15,7,true,(171089/1000000)⟩, ⟨16,5,true,(552727/1000000)⟩, ⟨17,4,false,(214903/250000)⟩, ⟨18,5,false,(435871/500000)⟩, ⟨19,12,true,(134691/1000000)⟩, ⟨20,1,true,(134691/1000000)⟩, ⟨21,3,false,(214903/250000)⟩, ⟨22,0,false,(18303/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((95857/500000),(18303/40000)), ((136759/1000000),(222557/500000)), ((569513/1000000),(214903/250000)), ((552727/1000000),(214903/250000)), ((569513/1000000),(214903/250000)), ((552727/1000000),(435871/500000)), ((458477/1000000),(411461/500000)), ((171089/1000000),(420771/1000000)), ((39421/250000),(20561/40000)), ((28159/62500),(777517/1000000)), ((384243/500000),1), ((199357/1000000),(25897/50000)), ((134691/1000000),(243303/500000)), ((373249/500000),1)]
def cutGroup3 : List Cut := [⟨22,4,true,(569513/1000000)⟩, ⟨23,1,false,(222557/500000)⟩, ⟨24,6,true,(458477/1000000)⟩, ⟨25,9,true,(28159/62500)⟩, ⟨26,13,true,(373249/500000)⟩, ⟨27,2,true,(569513/1000000)⟩, ⟨0,0,true,(95857/500000)⟩, ⟨1,1,true,(136759/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((95857/500000),(18303/40000)), ((136759/1000000),(222557/500000)), ((569513/1000000),(214433/250000)), ((559647/1000000),(214903/250000)), ((569513/1000000),(214903/250000)), ((552727/1000000),(54459/62500)), ((458477/1000000),(411461/500000)), ((171089/1000000),(420771/1000000)), ((39421/250000),(20561/40000)), ((28159/62500),(777517/1000000)), ((780823/1000000),1), ((205919/1000000),(515893/1000000)), ((136759/1000000),(29973/62500)), ((373249/500000),1)]
def cutGroup4 : List Cut := [⟨2,11,true,(205919/1000000)⟩, ⟨3,12,false,(29973/62500)⟩, ⟨4,12,true,(136759/1000000)⟩, ⟨6,2,false,(214433/250000)⟩, ⟨6,10,true,(780823/1000000)⟩, ⟨7,3,true,(559647/1000000)⟩, ⟨8,11,false,(515893/1000000)⟩, ⟨9,5,false,(54459/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((95857/500000),(18303/40000)), ((136759/1000000),(222557/500000)), ((569513/1000000),(214433/250000)), ((559647/1000000),(214903/250000)), ((569513/1000000),(214433/250000)), ((559647/1000000),(54459/62500)), ((458477/1000000),(819183/1000000)), ((172561/1000000),(82543/200000)), ((158851/1000000),(506857/1000000)), ((28159/62500),(155299/200000)), ((780823/1000000),1), ((205919/1000000),(515893/1000000)), ((136759/1000000),(29973/62500)), ((373249/500000),1)]
def cutGroup5 : List Cut := [⟨10,6,false,(819183/1000000)⟩, ⟨11,9,false,(155299/200000)⟩, ⟨12,8,false,(506857/1000000)⟩, ⟨13,7,false,(82543/200000)⟩, ⟨14,8,true,(158851/1000000)⟩, ⟨15,7,true,(172561/1000000)⟩, ⟨16,5,true,(559647/1000000)⟩, ⟨17,4,false,(214433/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((95857/500000),(227969/500000)), ((68453/500000),(110593/250000)), ((569513/1000000),(214433/250000)), ((559647/1000000),(214433/250000)), ((9021/15625),(214433/250000)), ((559647/1000000),(27219/31250)), ((92443/200000),(819183/1000000)), ((172561/1000000),(82543/200000)), ((158851/1000000),(506857/1000000)), ((28159/62500),(155299/200000)), ((780823/1000000),1), ((205919/1000000),(515893/1000000)), ((68453/500000),(29973/62500)), ((373249/500000),1)]
def cutGroup6 : List Cut := [⟨18,5,false,(27219/31250)⟩, ⟨19,12,true,(68453/500000)⟩, ⟨20,1,true,(68453/500000)⟩, ⟨21,3,false,(214433/250000)⟩, ⟨22,0,false,(227969/500000)⟩, ⟨22,4,true,(9021/15625)⟩, ⟨23,1,false,(110593/250000)⟩, ⟨24,6,true,(92443/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((97471/500000),(227969/500000)), ((3439/25000),(110593/250000)), ((9021/15625),(214433/250000)), ((559647/1000000),(214433/250000)), ((9021/15625),(214433/250000)), ((559647/1000000),(27219/31250)), ((92443/200000),(819183/1000000)), ((172561/1000000),(82543/200000)), ((158851/1000000),(506857/1000000)), ((451741/1000000),(155299/200000)), ((780823/1000000),1), ((210531/1000000),(515893/1000000)), ((3439/25000),(119041/250000)), ((149587/200000),1)]
def cutGroup7 : List Cut := [⟨25,9,true,(451741/1000000)⟩, ⟨26,13,true,(149587/200000)⟩, ⟨27,2,true,(9021/15625)⟩, ⟨0,0,true,(97471/500000)⟩, ⟨1,1,true,(3439/25000)⟩, ⟨2,11,true,(210531/1000000)⟩, ⟨3,12,false,(119041/250000)⟩, ⟨4,12,true,(3439/25000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((97471/500000),(227969/500000)), ((3439/25000),(110593/250000)), ((9021/15625),(171261/200000)), ((564417/1000000),(214433/250000)), ((9021/15625),(214433/250000)), ((559647/1000000),(174173/200000)), ((92443/200000),(408511/500000)), ((172561/1000000),(82543/200000)), ((158851/1000000),(503321/1000000)), ((451741/1000000),(775779/1000000)), ((78951/100000),1), ((210531/1000000),(514149/1000000)), ((3439/25000),(119041/250000)), ((149587/200000),1)]
def cutGroup8 : List Cut := [⟨6,2,false,(171261/200000)⟩, ⟨6,10,true,(78951/100000)⟩, ⟨7,3,true,(564417/1000000)⟩, ⟨8,11,false,(514149/1000000)⟩, ⟨9,5,false,(174173/200000)⟩, ⟨10,6,false,(408511/500000)⟩, ⟨11,9,false,(775779/1000000)⟩, ⟨12,8,false,(503321/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((97471/500000),(227969/500000)), ((3439/25000),(110593/250000)), ((9021/15625),(171261/200000)), ((564417/1000000),(214433/250000)), ((9021/15625),(171261/200000)), ((564417/1000000),(54413/62500)), ((92443/200000),(408511/500000)), ((174269/1000000),(205249/500000)), ((79761/500000),(503321/1000000)), ((113719/250000),(775779/1000000)), ((78951/100000),1), ((210531/1000000),(514149/1000000)), ((3439/25000),(119041/250000)), ((149587/200000),1)]
def cutGroup9 : List Cut := [⟨12,9,true,(452463/1000000)⟩, ⟨13,7,false,(205249/500000)⟩, ⟨14,8,true,(79761/500000)⟩, ⟨15,7,true,(174269/1000000)⟩, ⟨28,9,true,(113719/250000)⟩, ⟨16,5,true,(564417/1000000)⟩, ⟨17,4,false,(171261/200000)⟩, ⟨18,5,false,(54413/62500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((97471/500000),(56857/125000)), ((137641/1000000),(220163/500000)), ((9021/15625),(171261/200000)), ((564417/1000000),(171261/200000)), ((115969/200000),(171261/200000)), ((564417/1000000),(54413/62500)), ((464573/1000000),(408511/500000)), ((174269/1000000),(205249/500000)), ((79761/500000),(503321/1000000)), ((113719/250000),(775779/1000000)), ((78951/100000),1), ((210531/1000000),(514149/1000000)), ((137641/1000000),(119041/250000)), ((374543/500000),1)]
def cutGroup10 : List Cut := [⟨19,12,true,(137641/1000000)⟩, ⟨20,1,true,(137641/1000000)⟩, ⟨21,3,false,(171261/200000)⟩, ⟨22,0,false,(56857/125000)⟩, ⟨22,4,true,(115969/200000)⟩, ⟨23,1,false,(220163/500000)⟩, ⟨24,6,true,(464573/1000000)⟩, ⟨26,13,true,(374543/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨27,2,true,(115969/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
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
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  exact coordinate_bounds p hbox hs hstate52


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmpmppm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmppmm
