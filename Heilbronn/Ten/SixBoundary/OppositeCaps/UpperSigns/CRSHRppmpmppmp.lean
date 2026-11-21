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

/-! The scalar contradiction of the CR/SH route Rppmpmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmppmp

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,9) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) true] ++ base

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
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨189, false, (669643686151/1000000000000)⟩, ⟨158, false, (807212743319/1000000000000)⟩, ⟨149, false, (462707/1000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨378, false, (14299523837/25000000000)⟩, ⟨139, false, (42838108253/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨349, false, (164719824181/200000000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨345, false, (462707/1000000)⟩, ⟨124, false, (10942849079/12500000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨235, false, (748909/1000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨34, false, (102635439289/125000000000)⟩, ⟨25, false, (20485666139/31250000000)⟩, ⟨24, false, (81993482393/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨349, true, (140974202341/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (69186715909/200000000000)⟩, ⟨249, true, (60449825131/200000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨34, true, (69228359539/200000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17508367457/100000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,9) false (462707/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((462707/1000000))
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
    cap_seed hs (3,7,8) false (14299523837/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((14299523837/25000000000))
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
    cap_seed hs (3,4,1) true (174822144359/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((174822144359/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (462707/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((462707/1000000))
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
    cap_seed hs (2,3,8) true (402672642211/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((402672642211/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (748909/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((748909/1000000))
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
    cap_seed hs (0,3,9) true (25917669919/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((25917669919/31250000000))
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
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (69186715909/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-69186715909/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (60449825131/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-60449825131/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (537293/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-537293/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (69228359539/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-69228359539/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (17508367457/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-17508367457/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (2191148659/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2191148659/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,8) 6
def clause : Clause := [[(1,[238]), (-1,[236]), (-1,[368]), (-1,[268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,3,1,7⟩
def clause : Clause := [[(-1,[238, 178]), (-1,[128, 378]), (1,[278, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,3,6,9⟩
def clause : Clause := [[(1,[238, 689]), (-1,[268, 389]), (-1,[289, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [[(1,[246, 38]), (-1,[468, 23]), (-1,[268, 34]), (-1,[248, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (-1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(-1,[134, 268]), (-1,[148, 236]), (1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 8 3 4 6 7
def clause : Clause := [[(-1,[346, 278]), (1,[467, 238]), (-1,[367, 248]), (-1,[347, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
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
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 9 2 3 6 8
def clause : Clause := [[(-1,[236, 489]), (-1,[368, 249]), (-1,[268, 349]), (1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(1,[234, 168]), (-1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (7,0,2,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,2,6,7,8⟩
def clause : Clause := [[(1,[236, 378]), (-1,[237, 368]), (-1,[238, 367])]]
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
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(1,[136, 689]), (-1,[368, 169]), (-1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 4 5 1 6 8
def clause : Clause := [[(-1,[156, 348]), (-1,[168, 345]), (1,[568, 134]), (-1,[158, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(1,[234, 678]), (-1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(1,[36]), (1,[67]), (-1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [[(-1,[236]), (-1,[268]), (1,[238]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(1,[134, 478]), (-1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨8,2,3,6,7⟩
def clause : Clause := [[(1,[238, 678]), (-1,[268, 378]), (-1,[278, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (2,1,7,6,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 8 0 2 3 4
def clause : Clause := [[(-1,[23, 468]), (1,[234, 68]), (-1,[34, 268]), (-1,[24, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [[(1,[134, 468]), (-1,[346, 148]), (-1,[348, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(-1,[13, 146]), (-1,[14, 136]), (1,[16, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,3,4,1)
def clause : Clause := [[(1,[234]), (1,[124]), (-1,[123]), (-1,[134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,0,2,6,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.1
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,1,7,6,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 54, 44], ⟨236, false, (216673/1000000)⟩⟩, ⟨.polynomial 1, [6, 46, 45], ⟨678, false, (385981/1000000)⟩⟩, ⟨.polynomial 2, [82, 69, 79, 75, 24], ⟨13, true, (23161/200000)⟩⟩, ⟨.polynomial 3, [83, 61, 80, 65, 26], ⟨123, true, (115733/1000000)⟩⟩, ⟨.polynomial 4, [0, 61, 64, 62, 19], ⟨128, true, (245847/1000000)⟩⟩, ⟨.polynomial 5, [85, 57, 2, 67, 26], ⟨123, true, (23591/200000)⟩⟩, ⟨.polynomial 6, [79, 55, 77, 59, 27], ⟨358, true, (104133/1000000)⟩⟩, ⟨.polynomial 7, [1, 56, 67, 59, 14], ⟨234, true, (59303/200000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (59303/200000)⟩, ⟨358, true, (104133/1000000)⟩, ⟨123, true, (23591/200000)⟩, ⟨128, true, (245847/1000000)⟩, ⟨123, true, (115733/1000000)⟩, ⟨13, true, (23161/200000)⟩, ⟨678, false, (385981/1000000)⟩, ⟨236, false, (216673/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [2, 57, 68, 60, 23], ⟨138, true, (39133/125000)⟩⟩, ⟨.polynomial 8, [61, 52, 60, 55, 18], ⟨136, true, (10987/100000)⟩⟩, ⟨.polynomial 9, [84, 44, 79, 59, 20], ⟨48, true, (28033/200000)⟩⟩, ⟨.polynomial 10, [3, 45, 69, 60, 21], ⟨248, true, (75903/500000)⟩⟩, ⟨.polynomial 11, [70, 39, 7, 47, 15], ⟨127, true, (2491/25000)⟩⟩, ⟨.polynomial 12, [65, 43, 59, 52, 21], ⟨149, true, (114211/1000000)⟩⟩, ⟨.polynomial 13, [66, 41, 5, 49, 17], ⟨137, true, (12813/100000)⟩⟩, ⟨.polynomial 14, [75, 42, 10, 57, 22], ⟨278, true, (34253/250000)⟩⟩]
def state1 : List Endpoint := [⟨278, true, (34253/250000)⟩, ⟨137, true, (12813/100000)⟩, ⟨149, true, (114211/1000000)⟩, ⟨127, true, (2491/25000)⟩, ⟨248, true, (75903/500000)⟩, ⟨48, true, (28033/200000)⟩, ⟨136, true, (10987/100000)⟩, ⟨138, true, (39133/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [76, 41, 11, 56, 23], ⟨289, true, (10611/50000)⟩⟩, ⟨.polynomial 16, [71, 57, 0, 61, 30], ⟨689, true, (2269/20000)⟩⟩, ⟨.polynomial 17, [51, 98, 72, 92, 6, 90, 38], ⟨246, true, (25983/250000)⟩⟩, ⟨.polynomial 18, [11, 83, 71, 94, 13, 87, 31], ⟨37, true, (29439/250000)⟩⟩, ⟨.polynomial 19, [72, 96, 89, 81, 17, 1, 41], ⟨126, true, (24973/200000)⟩⟩, ⟨.polynomial 20, [73, 75, 55, 82, 70, 0, 28], ⟨246, true, (147973/1000000)⟩⟩, ⟨.polynomial 21, [73, 6, 67, 10, 72, 76, 35], ⟨467, true, (131141/1000000)⟩⟩, ⟨.polynomial 22, [93, 8, 61, 20, 89, 75, 31], ⟨47, true, (56287/500000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (56287/500000)⟩, ⟨467, true, (131141/1000000)⟩, ⟨246, true, (147973/1000000)⟩, ⟨126, true, (24973/200000)⟩, ⟨37, true, (29439/250000)⟩, ⟨246, true, (25983/250000)⟩, ⟨689, true, (2269/20000)⟩, ⟨289, true, (10611/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [59, 64, 51, 72, 58, 65, 30], ⟨478, true, (7123/62500)⟩⟩, ⟨.polynomial 24, [98, 60, 91, 77, 5, 64, 43], ⟨357, true, (43017/250000)⟩⟩, ⟨.polynomial 25, [0, 60, 68, 65, 19, 61, 36], ⟨578, true, (106181/1000000)⟩⟩, ⟨.polynomial 26, [69, 13, 67, 62, 68, 61, 37], ⟨789, true, (95821/1000000)⟩⟩, ⟨.polynomial 27, [89, 60, 72, 84, 82, 76, 41], ⟨469, true, (156403/1000000)⟩⟩, ⟨.polynomial 28, [109, 58, 102, 83, 107, 73, 43], ⟨68, true, (25003/250000)⟩⟩, ⟨.polynomial 29, [82, 84, 88, 74, 24, 63, 45], ⟨168, true, (48001/250000)⟩⟩, ⟨.polynomial 30, [84, 0, 70, 75, 78, 64, 41], ⟨568, true, (49267/500000)⟩⟩]
def state3 : List Endpoint := [⟨568, true, (49267/500000)⟩, ⟨168, true, (48001/250000)⟩, ⟨68, true, (25003/250000)⟩, ⟨469, true, (156403/1000000)⟩, ⟨789, true, (95821/1000000)⟩, ⟨578, true, (106181/1000000)⟩, ⟨357, true, (43017/250000)⟩, ⟨478, true, (7123/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [105, 59, 99, 74, 29, 5, 40], ⟨78, true, (80277/500000)⟩⟩, ⟨.polynomial 32, [25, 58, 91, 73, 27, 65, 43], ⟨289, true, (55737/200000)⟩⟩, ⟨.polynomial 33, [106, 4, 78], ⟨38, true, (71503/250000)⟩⟩, ⟨.polynomial 34, [11, 99, 70], ⟨14, true, (149287/500000)⟩⟩, ⟨.polynomial 35, [97, 14, 87], ⟨234, true, (333973/1000000)⟩⟩, ⟨.polynomial 36, [47, 22, 72], ⟨347, false, (652981/1000000)⟩⟩, ⟨.polynomial 37, [89, 83, 15], ⟨347, true, (317141/1000000)⟩⟩, ⟨.polynomial 38, [90, 82, 10], ⟨349, true, (342403/1000000)⟩⟩]
def state4 : List Endpoint := [⟨349, true, (342403/1000000)⟩, ⟨347, true, (317141/1000000)⟩, ⟨347, false, (652981/1000000)⟩, ⟨234, true, (333973/1000000)⟩, ⟨14, true, (149287/500000)⟩, ⟨38, true, (71503/250000)⟩, ⟨289, true, (55737/200000)⟩, ⟨78, true, (80277/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨349, true, (342403/1000000)⟩, ⟨347, true, (317141/1000000)⟩, ⟨347, false, (652981/1000000)⟩, ⟨234, true, (333973/1000000)⟩, ⟨14, true, (149287/500000)⟩, ⟨38, true, (71503/250000)⟩, ⟨289, true, (55737/200000)⟩, ⟨78, true, (80277/500000)⟩, ⟨568, true, (49267/500000)⟩, ⟨168, true, (48001/250000)⟩, ⟨68, true, (25003/250000)⟩, ⟨789, true, (95821/1000000)⟩, ⟨578, true, (106181/1000000)⟩, ⟨478, true, (7123/62500)⟩, ⟨47, true, (56287/500000)⟩, ⟨689, true, (2269/20000)⟩, ⟨137, true, (12813/100000)⟩, ⟨149, true, (114211/1000000)⟩, ⟨127, true, (2491/25000)⟩, ⟨48, true, (28033/200000)⟩, ⟨136, true, (10987/100000)⟩, ⟨358, true, (104133/1000000)⟩, ⟨678, false, (385981/1000000)⟩, ⟨236, false, (216673/1000000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨158, false, (807212743319/1000000000000)⟩, ⟨149, false, (462707/1000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨139, false, (42838108253/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨349, false, (164719824181/200000000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨345, false, (462707/1000000)⟩, ⟨124, false, (10942849079/12500000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨235, false, (748909/1000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (69186715909/200000000000)⟩, ⟨249, true, (60449825131/200000000000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨34, true, (69228359539/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17508367457/100000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 22, 25, 26, 27, 29, 30, 33, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 66, 67, 68, 70, 71, 73, 75, 76, 77, 79, 81, 83, 84, 85, 87, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 107, 110, 112, 113, 114, 117, 118, 119, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [20, 57, 9], ⟨138, true, (197437/500000)⟩⟩, ⟨.polynomial 40, [58, 57, 16], ⟨389, true, (5989/20000)⟩⟩, ⟨.polynomial 41, [53, 15, 48], ⟨148, true, (4687/15625)⟩⟩, ⟨.polynomial 42, [52, 15, 49], ⟨158, true, (292181/1000000)⟩⟩, ⟨.polynomial 43, [50, 49, 15], ⟨189, true, (281821/1000000)⟩⟩, ⟨.polynomial 44, [12, 27], ⟨67, true, (12497/125000)⟩⟩, ⟨.polynomial 45, [7, 40], ⟨357, true, (2714/15625)⟩⟩, ⟨.polynomial 46, [4, 31], ⟨489, true, (25903/250000)⟩⟩]
def state5 : List Endpoint := [⟨489, true, (25903/250000)⟩, ⟨357, true, (2714/15625)⟩, ⟨67, true, (12497/125000)⟩, ⟨189, true, (281821/1000000)⟩, ⟨158, true, (292181/1000000)⟩, ⟨148, true, (4687/15625)⟩, ⟨389, true, (5989/20000)⟩, ⟨138, true, (197437/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [11], ⟨123, true, (333973/1000000)⟩⟩, ⟨.polynomial 48, [84], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 49, [72], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 50, [], ⟨348, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [55, 69, 22, 89, 54, 51], ⟨69, false, (711561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [56, 70, 23, 90, 89, 76, 66], ⟨456, true, (114609/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [55, 65, 86, 28, 87, 66, 62], ⟨579, true, (116013/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 64, 87, 89, 97, 83, 82], ⟨247, true, (22719/100000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (22719/100000)⟩, ⟨579, true, (116013/1000000)⟩, ⟨456, true, (114609/1000000)⟩, ⟨69, false, (711561/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (333973/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [56, 65, 88, 90, 35, 69, 13], ⟨478, true, (16129/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 61, 88, 11, 93, 3, 69], ⟨457, true, (107053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,3, true⟩, [54, 75, 82, 88, 101, 61], ⟨36, false, (131527/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [55, 76, 83, 89, 101, 98, 38], ⟨46, true, (195849/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 3,1, false⟩, [56, 77, 84, 90, 11, 50], ⟨136, false, (294147/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,5, false⟩, [57, 78, 85, 91, 89, 84, 74], ⟨456, true, (120873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [58, 79, 86, 92, 89, 84, 19], ⟨146, true, (55723/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [59, 80, 87, 93, 7, 24, 6], ⟨467, true, (195147/1000000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (195147/1000000)⟩, ⟨146, true, (55723/125000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨136, false, (294147/1000000)⟩, ⟨46, true, (195849/1000000)⟩, ⟨36, false, (131527/500000)⟩, ⟨457, true, (107053/1000000)⟩, ⟨478, true, (16129/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [60, 81, 88, 94, 90, 24, 16], ⟨469, true, (204639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [61, 82, 89, 95, 90, 84, 21], ⟨156, true, (72241/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [62, 83, 90, 96, 44, 42, 72], ⟨167, true, (102647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [63, 84, 91, 97, 33, 25], ⟨689, true, (33381/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 6,8, false⟩, [63, 79, 46, 12, 92, 78, 37], ⟨678, true, (118693/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [62, 80, 45, 30, 112, 111, 109], ⟨27, true, (52531/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [32, 6, 88, 91, 113, 112, 0], ⟨26, true, (53219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [33, 7, 89, 92, 93, 47], ⟨136, true, (11709/100000)⟩⟩]
def state8 : List Endpoint := [⟨136, true, (11709/100000)⟩, ⟨26, true, (53219/500000)⟩, ⟨27, true, (52531/500000)⟩, ⟨678, true, (118693/1000000)⟩, ⟨689, true, (33381/250000)⟩, ⟨167, true, (102647/1000000)⟩, ⟨156, true, (72241/200000)⟩, ⟨469, true, (204639/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [64, 7, 88, 93, 65, 49], ⟨146, false, (663807/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 1,9, false⟩, [65, 8, 89, 94, 62, 59], ⟨169, false, (582867/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [65, 83, 50, 27, 94, 87, 31], ⟨478, true, (33549/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [64, 80, 90, 51, 56, 31, 82], ⟨578, true, (1899/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [3, 9, 12, 87, 118, 116, 5], ⟨27, true, (107607/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [64, 83, 2, 88, 40, 28, 106], ⟨237, true, (148043/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [65, 84, 3, 89, 71, 98], ⟨347, false, (639849/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [66, 85, 4, 90, 102, 70, 60], ⟨357, false, (621129/1000000)⟩⟩]
def state9 : List Endpoint := [⟨357, false, (621129/1000000)⟩, ⟨347, false, (639849/1000000)⟩, ⟨237, true, (148043/500000)⟩, ⟨27, true, (107607/1000000)⟩, ⟨578, true, (1899/15625)⟩, ⟨478, true, (33549/250000)⟩, ⟨169, false, (582867/1000000)⟩, ⟨146, false, (663807/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨357, false, (621129/1000000)⟩, ⟨347, false, (639849/1000000)⟩, ⟨237, true, (148043/500000)⟩, ⟨27, true, (107607/1000000)⟩, ⟨578, true, (1899/15625)⟩, ⟨478, true, (33549/250000)⟩, ⟨169, false, (582867/1000000)⟩, ⟨136, true, (11709/100000)⟩, ⟨678, true, (118693/1000000)⟩, ⟨689, true, (33381/250000)⟩, ⟨167, true, (102647/1000000)⟩, ⟨156, true, (72241/200000)⟩, ⟨467, true, (195147/1000000)⟩, ⟨146, true, (55723/125000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨136, false, (294147/1000000)⟩, ⟨46, true, (195849/1000000)⟩, ⟨36, false, (131527/500000)⟩, ⟨457, true, (107053/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨579, true, (116013/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (333973/1000000)⟩, ⟨189, true, (281821/1000000)⟩, ⟨158, true, (292181/1000000)⟩, ⟨138, true, (197437/500000)⟩, ⟨234, true, (333973/1000000)⟩, ⟨14, true, (149287/500000)⟩, ⟨38, true, (71503/250000)⟩, ⟨568, true, (49267/500000)⟩, ⟨168, true, (48001/250000)⟩, ⟨149, true, (114211/1000000)⟩, ⟨236, false, (216673/1000000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨158, false, (807212743319/1000000000000)⟩, ⟨148, false, (14618945673/20000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨139, false, (42838108253/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨235, false, (748909/1000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (69186715909/200000000000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨238, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17508367457/100000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 30, 31, 35, 36, 39, 43, 44, 45, 48, 49, 57, 63, 64, 65, 67, 68, 69, 70, 71, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118, 120, 121, 122, 123] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [37, 53, 5, 58, 69, 27], ⟨137, true, (138539/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [38, 54, 6, 59, 22, 41], ⟨378, false, (546101/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 55, 6, 58, 84, 25, 32], ⟨37, true, (154783/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 54, 55, 13, 29, 34, 57], ⟨578, true, (125663/1000000)⟩⟩, ⟨.polynomial 51, [85, 20, 72], ⟨34, true, (381849/1000000)⟩⟩, ⟨.polynomial 52, [2, 81, 67], ⟨39, true, (247783/500000)⟩⟩, ⟨.polynomial 53, [84, 82, 26], ⟨59, true, (302013/1000000)⟩⟩, ⟨.polynomial 54, [75, 72, 19], ⟨347, true, (381147/1000000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (381147/1000000)⟩, ⟨59, true, (302013/1000000)⟩, ⟨39, true, (247783/500000)⟩, ⟨34, true, (381849/1000000)⟩, ⟨578, true, (125663/1000000)⟩, ⟨37, true, (154783/500000)⟩, ⟨378, false, (546101/1000000)⟩, ⟨137, true, (138539/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [15, 72, 40], ⟨138, true, (201047/500000)⟩⟩, ⟨.polynomial 56, [8, 71, 61], ⟨139, true, (324539/1000000)⟩⟩, ⟨.polynomial 1, [75, 74, 18], ⟨378, true, (304693/1000000)⟩⟩, ⟨.polynomial 57, [75, 74, 20], ⟨389, true, (79881/250000)⟩⟩, ⟨.polynomial 58, [70, 17, 65], ⟨148, true, (80049/250000)⟩⟩, ⟨.polynomial 59, [69, 9, 66], ⟨158, true, (311663/1000000)⟩⟩, ⟨.polynomial 60, [24, 66, 65], ⟨169, true, (288647/1000000)⟩⟩, ⟨.polynomial 61, [45, 78, 9, 79, 53], ⟨36, true, (1061/10000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (1061/10000)⟩, ⟨169, true, (288647/1000000)⟩, ⟨158, true, (311663/1000000)⟩, ⟨148, true, (80049/250000)⟩, ⟨389, true, (79881/250000)⟩, ⟨378, true, (304693/1000000)⟩, ⟨139, true, (324539/1000000)⟩, ⟨138, true, (201047/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [18, 80, 91, 81, 14], ⟨236, true, (6121/62500)⟩⟩, ⟨.polynomial 63, [86, 82, 85, 16, 18], ⟨136, true, (60503/500000)⟩⟩, ⟨.polynomial 9, [13, 5, 47, 85, 60], ⟨48, true, (171641/1000000)⟩⟩, ⟨.polynomial 64, [79, 52, 78, 6, 41], ⟨489, true, (5281/40000)⟩⟩, ⟨.polynomial 65, [80, 75, 79, 6, 42], ⟨589, true, (24597/200000)⟩⟩, ⟨.polynomial 66, [45, 34, 94, 3, 63], ⟨126, true, (2447/10000)⟩⟩, ⟨.polynomial 67, [46, 80, 95, 21, 64], ⟨127, true, (7543/62500)⟩⟩, ⟨.polynomial 12, [92, 78, 13, 84, 64], ⟨149, true, (120781/1000000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (120781/1000000)⟩, ⟨127, true, (7543/62500)⟩, ⟨126, true, (2447/10000)⟩, ⟨589, true, (24597/200000)⟩, ⟨489, true, (5281/40000)⟩, ⟨48, true, (171641/1000000)⟩, ⟨136, true, (60503/500000)⟩, ⟨236, true, (6121/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [93, 77, 15, 82, 61], ⟨137, true, (69729/500000)⟩⟩, ⟨.polynomial 68, [93, 10, 88, 38, 40], ⟨469, true, (232203/1000000)⟩⟩, ⟨.polynomial 69, [90, 11, 89, 58, 41], ⟨689, true, (75983/500000)⟩⟩, ⟨.polynomial 20, [96, 98, 14, 10, 94, 5, 67], ⟨246, true, (171967/1000000)⟩⟩, ⟨.polynomial 70, [39, 95, 60, 98, 14, 96, 70], ⟨568, true, (19913/200000)⟩⟩, ⟨.polynomial 22, [109, 4, 47, 52, 107, 98, 70], ⟨47, true, (68391/500000)⟩⟩, ⟨.polynomial 71, [88, 94, 83, 98, 17, 95, 45], ⟨478, true, (160043/1000000)⟩⟩, ⟨.polynomial 24, [113, 89, 109, 100, 28, 92, 79], ⟨357, true, (102097/500000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (102097/500000)⟩, ⟨478, true, (160043/1000000)⟩, ⟨47, true, (68391/500000)⟩, ⟨568, true, (19913/200000)⟩, ⟨246, true, (171967/1000000)⟩, ⟨689, true, (75983/500000)⟩, ⟨469, true, (232203/1000000)⟩, ⟨137, true, (69729/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [21, 8, 20, 90, 94, 19, 74], ⟨789, true, (110163/1000000)⟩⟩, ⟨.polynomial 72, [20, 1, 24, 51, 100, 89, 75], ⟨578, true, (133937/1000000)⟩⟩, ⟨.polynomial 28, [120, 5, 116, 105, 118, 98, 78], ⟨68, true, (100827/1000000)⟩⟩, ⟨.polynomial 29, [104, 106, 108, 99, 59, 92, 80], ⟨168, true, (44549/200000)⟩⟩, ⟨.polynomial 73, [28, 107, 55, 100, 38, 93, 81], ⟨678, true, (128703/1000000)⟩⟩, ⟨.polynomial 31, [119, 90, 116, 26, 60, 3, 78], ⟨78, true, (79/400)⟩⟩, ⟨.polynomial 74, [66, 91, 111, 27, 62, 7, 80], ⟨278, true, (283967/1000000)⟩⟩, ⟨.polynomial 32, [67, 64, 112, 27, 63, 19, 81], ⟨289, true, (354521/1000000)⟩⟩]
def state14 : List Endpoint := [⟨289, true, (354521/1000000)⟩, ⟨278, true, (283967/1000000)⟩, ⟨78, true, (79/400)⟩, ⟨678, true, (128703/1000000)⟩, ⟨168, true, (44549/200000)⟩, ⟨68, true, (100827/1000000)⟩, ⟨578, true, (133937/1000000)⟩, ⟨789, true, (110163/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨289, true, (354521/1000000)⟩, ⟨278, true, (283967/1000000)⟩, ⟨78, true, (79/400)⟩, ⟨678, true, (128703/1000000)⟩, ⟨168, true, (44549/200000)⟩, ⟨68, true, (100827/1000000)⟩, ⟨578, true, (133937/1000000)⟩, ⟨789, true, (110163/1000000)⟩, ⟨478, true, (160043/1000000)⟩, ⟨47, true, (68391/500000)⟩, ⟨246, true, (171967/1000000)⟩, ⟨689, true, (75983/500000)⟩, ⟨469, true, (232203/1000000)⟩, ⟨137, true, (69729/500000)⟩, ⟨149, true, (120781/1000000)⟩, ⟨127, true, (7543/62500)⟩, ⟨589, true, (24597/200000)⟩, ⟨48, true, (171641/1000000)⟩, ⟨136, true, (60503/500000)⟩, ⟨236, true, (6121/62500)⟩, ⟨36, true, (1061/10000)⟩, ⟨138, true, (201047/500000)⟩, ⟨347, true, (381147/1000000)⟩, ⟨59, true, (302013/1000000)⟩, ⟨39, true, (247783/500000)⟩, ⟨37, true, (154783/500000)⟩, ⟨378, false, (546101/1000000)⟩, ⟨357, false, (621129/1000000)⟩, ⟨347, false, (639849/1000000)⟩, ⟨237, true, (148043/500000)⟩, ⟨27, true, (107607/1000000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨46, true, (195849/1000000)⟩, ⟨36, false, (131527/500000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨236, false, (216673/1000000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨139, false, (42838108253/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨235, false, (748909/1000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (69186715909/200000000000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17508367457/100000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 31, 32, 33, 34, 37, 38, 40, 41, 42, 43, 54, 56, 57, 59, 61, 62, 63, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 120, 122, 123, 124, 125, 126] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [20, 32, 69], ⟨34, true, (394949/1000000)⟩⟩, ⟨.polynomial 76, [34, 26, 67], ⟨67, true, (17439/125000)⟩⟩, ⟨.polynomial 33, [22, 7, 67], ⟨38, true, (299927/1000000)⟩⟩, ⟨.polynomial 34, [12, 80, 62], ⟨14, true, (161391/500000)⟩⟩, ⟨.polynomial 35, [23, 14, 73], ⟨234, true, (362903/1000000)⟩⟩, ⟨.polynomial 77, [24, 77, 70], ⟨238, true, (8873/31250)⟩⟩, ⟨.polynomial 78, [50, 75, 24], ⟨146, false, (132021/200000)⟩⟩, ⟨.polynomial 79, [51, 42, 28], ⟨148, false, (721017/1000000)⟩⟩]
def state15 : List Endpoint := [⟨148, false, (721017/1000000)⟩, ⟨146, false, (132021/200000)⟩, ⟨238, true, (8873/31250)⟩, ⟨234, true, (362903/1000000)⟩, ⟨14, true, (161391/500000)⟩, ⟨38, true, (299927/1000000)⟩, ⟨67, true, (17439/125000)⟩, ⟨34, true, (394949/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [77, 72, 20], ⟨349, true, (418203/1000000)⟩⟩, ⟨.polynomial 39, [27, 74, 13], ⟨138, true, (436751/1000000)⟩⟩, ⟨.polynomial 80, [76, 75, 13], ⟨378, true, (314703/1000000)⟩⟩, ⟨.polynomial 40, [76, 75, 22], ⟨389, true, (168983/500000)⟩⟩, ⟨.polynomial 41, [71, 20, 67], ⟨148, true, (346043/1000000)⟩⟩, ⟨.polynomial 42, [70, 19, 68], ⟨158, true, (319937/1000000)⟩⟩, ⟨.polynomial 43, [69, 68, 21], ⟨189, true, (296163/1000000)⟩⟩, ⟨.polynomial 81, [4, 42], ⟨358, true, (61813/500000)⟩⟩]
def state16 : List Endpoint := [⟨358, true, (61813/500000)⟩, ⟨189, true, (296163/1000000)⟩, ⟨158, true, (319937/1000000)⟩, ⟨148, true, (346043/1000000)⟩, ⟨389, true, (168983/500000)⟩, ⟨378, true, (314703/1000000)⟩, ⟨138, true, (436751/1000000)⟩, ⟨349, true, (418203/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [11], ⟨123, true, (362903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [69, 82, 22, 37, 68, 65], ⟨69, false, (711493/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [68, 77, 95, 27, 41, 78, 74], ⟨579, true, (5943/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [1, 72, 95, 17, 98, 50, 79], ⟨457, true, (107873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [65, 85, 92, 39, 103, 19, 37], ⟨46, true, (112029/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [66, 86, 93, 40, 51, 46, 23], ⟨67, true, (88057/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 3,1, false⟩, [67, 87, 94, 41, 5, 64], ⟨136, false, (57493/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [68, 88, 95, 42, 97, 93, 10], ⟨146, true, (29411/62500)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (29411/62500)⟩, ⟨136, false, (57493/200000)⟩, ⟨67, true, (88057/500000)⟩, ⟨46, true, (112029/500000)⟩, ⟨457, true, (107873/1000000)⟩, ⟨579, true, (5943/50000)⟩, ⟨69, false, (711493/1000000)⟩, ⟨123, true, (362903/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [69, 89, 96, 43, 58, 46, 32], ⟨467, true, (28327/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [70, 90, 97, 44, 98, 92, 11], ⟨156, true, (18807/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [71, 91, 98, 45, 41, 39, 81], ⟨167, true, (27531/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [72, 92, 99, 46, 28, 16], ⟨678, true, (69133/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [73, 93, 100, 47, 28, 16], ⟨689, true, (79967/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [73, 5, 47, 98, 20, 43], ⟨469, true, (237989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [74, 89, 43, 52, 98, 17], ⟨478, true, (160783/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [59, 6, 97, 100, 115, 114, 61], ⟨26, true, (107083/1000000)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (107083/1000000)⟩, ⟨478, true, (160783/1000000)⟩, ⟨469, true, (237989/1000000)⟩, ⟨689, true, (79967/500000)⟩, ⟨678, true, (69133/500000)⟩, ⟨167, true, (27531/250000)⟩, ⟨156, true, (18807/50000)⟩, ⟨467, true, (28327/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [60, 7, 98, 101, 102, 45], ⟨136, true, (6057/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [74, 87, 96, 46, 17, 19, 49], ⟨578, true, (29959/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [60, 6, 99, 100, 63, 28], ⟨236, true, (12347/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [75, 6, 99, 100, 32, 59], ⟨36, true, (107989/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [29, 9, 11, 95, 119, 117, 4], ⟨27, true, (13589/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [29, 92, 6, 96, 32, 20, 31], ⟨237, true, (31173/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [30, 93, 7, 97, 109, 81, 22], ⟨357, false, (615151/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [31, 94, 8, 98, 109, 29], ⟨137, true, (145849/1000000)⟩⟩]
def state19 : List Endpoint := [⟨137, true, (145849/1000000)⟩, ⟨357, false, (615151/1000000)⟩, ⟨237, true, (31173/100000)⟩, ⟨27, true, (13589/125000)⟩, ⟨36, true, (107989/1000000)⟩, ⟨236, true, (12347/125000)⟩, ⟨578, true, (29959/200000)⟩, ⟨136, true, (6057/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨137, true, (145849/1000000)⟩, ⟨357, false, (615151/1000000)⟩, ⟨237, true, (31173/100000)⟩, ⟨27, true, (13589/125000)⟩, ⟨36, true, (107989/1000000)⟩, ⟨236, true, (12347/125000)⟩, ⟨578, true, (29959/200000)⟩, ⟨136, true, (6057/50000)⟩, ⟨478, true, (160783/1000000)⟩, ⟨469, true, (237989/1000000)⟩, ⟨689, true, (79967/500000)⟩, ⟨678, true, (69133/500000)⟩, ⟨167, true, (27531/250000)⟩, ⟨156, true, (18807/50000)⟩, ⟨467, true, (28327/125000)⟩, ⟨146, true, (29411/62500)⟩, ⟨136, false, (57493/200000)⟩, ⟨67, true, (88057/500000)⟩, ⟨46, true, (112029/500000)⟩, ⟨457, true, (107873/1000000)⟩, ⟨579, true, (5943/50000)⟩, ⟨123, true, (362903/1000000)⟩, ⟨189, true, (296163/1000000)⟩, ⟨148, false, (721017/1000000)⟩, ⟨14, true, (161391/500000)⟩, ⟨38, true, (299927/1000000)⟩, ⟨278, true, (283967/1000000)⟩, ⟨168, true, (44549/200000)⟩, ⟨68, true, (100827/1000000)⟩, ⟨789, true, (110163/1000000)⟩, ⟨246, true, (171967/1000000)⟩, ⟨149, true, (120781/1000000)⟩, ⟨39, true, (247783/500000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨236, false, (216673/1000000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨139, false, (42838108253/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨235, false, (748909/1000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (69186715909/200000000000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17508367457/100000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 32, 36, 37, 41, 44, 45, 47, 50, 54, 64, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [23, 55, 8, 59, 35, 42], ⟨378, false, (544119/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [40, 30, 55, 56, 38, 26, 33], ⟨37, true, (155991/500000)⟩⟩, ⟨.polynomial 51, [6, 20, 71], ⟨34, true, (425047/1000000)⟩⟩, ⟨.polynomial 82, [7, 31, 68], ⟨38, true, (37727/125000)⟩⟩, ⟨.polynomial 52, [2, 80, 67], ⟨39, true, (248991/500000)⟩⟩, ⟨.polynomial 53, [83, 81, 25], ⟨59, true, (15243/50000)⟩⟩, ⟨.polynomial 83, [11, 36, 75], ⟨234, true, (363743/1000000)⟩⟩, ⟨.polynomial 0, [12, 79, 72], ⟨238, true, (35597/125000)⟩⟩]
def state20 : List Endpoint := [⟨238, true, (35597/125000)⟩, ⟨234, true, (363743/1000000)⟩, ⟨59, true, (15243/50000)⟩, ⟨39, true, (248991/500000)⟩, ⟨38, true, (37727/125000)⟩, ⟨34, true, (425047/1000000)⟩, ⟨37, true, (155991/500000)⟩, ⟨378, false, (544119/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 84, [52, 8, 67], ⟨347, false, (317631/500000)⟩⟩, ⟨.polynomial 54, [78, 75, 23], ⟨347, true, (51577/125000)⟩⟩, ⟨.polynomial 85, [79, 74, 19], ⟨349, true, (423989/1000000)⟩⟩, ⟨.polynomial 55, [18, 76, 38], ⟨138, true, (87377/200000)⟩⟩, ⟨.polynomial 56, [12, 75, 66], ⟨139, true, (331849/1000000)⟩⟩, ⟨.polynomial 1, [79, 78, 24], ⟨378, true, (162133/500000)⟩⟩, ⟨.polynomial 57, [79, 78, 24], ⟨389, true, (172967/500000)⟩⟩, ⟨.polynomial 58, [74, 23, 70], ⟨148, true, (346783/1000000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (346783/1000000)⟩, ⟨389, true, (172967/500000)⟩, ⟨378, true, (162133/500000)⟩, ⟨139, true, (331849/1000000)⟩, ⟨138, true, (87377/200000)⟩, ⟨349, true, (423989/1000000)⟩, ⟨347, true, (51577/125000)⟩, ⟨347, false, (317631/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 59, [73, 22, 71], ⟨158, true, (67159/200000)⟩⟩, ⟨.polynomial 60, [29, 71, 70], ⟨169, true, (74031/250000)⟩⟩, ⟨.polynomial 61, [14, 82, 13, 83, 58], ⟨36, true, (54287/500000)⟩⟩, ⟨.polynomial 62, [21, 84, 11, 85, 18], ⟨236, true, (101953/1000000)⟩⟩, ⟨.polynomial 63, [90, 86, 89, 20, 11], ⟨136, true, (2459/20000)⟩⟩, ⟨.polynomial 9, [18, 5, 45, 89, 65], ⟨48, true, (202969/1000000)⟩⟩, ⟨.polynomial 86, [12, 6, 90, 81, 66], ⟨478, true, (17359/100000)⟩⟩, ⟨.polynomial 64, [84, 54, 83, 7, 59], ⟨489, true, (71051/500000)⟩⟩]
def state22 : List Endpoint := [⟨489, true, (71051/500000)⟩, ⟨478, true, (17359/100000)⟩, ⟨48, true, (202969/1000000)⟩, ⟨136, true, (2459/20000)⟩, ⟨236, true, (101953/1000000)⟩, ⟨36, true, (54287/500000)⟩, ⟨169, true, (74031/250000)⟩, ⟨158, true, (67159/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [85, 80, 84, 7, 60], ⟨589, true, (1629/12500)⟩⟩, ⟨.polynomial 66, [46, 40, 99, 4, 69], ⟨126, true, (135471/500000)⟩⟩, ⟨.polynomial 67, [47, 85, 100, 26, 70], ⟨127, true, (6413/50000)⟩⟩, ⟨.polynomial 12, [97, 83, 14, 89, 70], ⟨149, true, (24367/200000)⟩⟩, ⟨.polynomial 13, [98, 83, 16, 87, 51], ⟨137, true, (72933/500000)⟩⟩, ⟨.polynomial 68, [98, 11, 93, 44, 45], ⟨469, true, (6201/25000)⟩⟩, ⟨.polynomial 87, [102, 16, 56, 95, 75], ⟨678, true, (5619/40000)⟩⟩, ⟨.polynomial 20, [101, 103, 15, 11, 99, 5, 73], ⟨246, true, (181297/1000000)⟩⟩]
def state23 : List Endpoint := [⟨246, true, (181297/1000000)⟩, ⟨678, true, (5619/40000)⟩, ⟨469, true, (6201/25000)⟩, ⟨137, true, (72933/500000)⟩, ⟨149, true, (24367/200000)⟩, ⟨127, true, (6413/50000)⟩, ⟨126, true, (135471/500000)⟩, ⟨589, true, (1629/12500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 70, [45, 100, 59, 103, 15, 101, 76], ⟨568, true, (541/5000)⟩⟩, ⟨.polynomial 88, [60, 22, 55, 102, 15, 101, 77], ⟨689, true, (85529/500000)⟩⟩, ⟨.polynomial 22, [113, 5, 53, 71, 112, 104, 77], ⟨47, true, (69179/500000)⟩⟩, ⟨.polynomial 26, [21, 7, 20, 94, 98, 19, 79], ⟨789, true, (118897/1000000)⟩⟩, ⟨.polynomial 28, [120, 3, 116, 108, 118, 101, 82], ⟨68, true, (101899/1000000)⟩⟩, ⟨.polynomial 29, [107, 109, 111, 102, 58, 95, 84], ⟨168, true, (113431/500000)⟩⟩, ⟨.polynomial 74, [31, 93, 112, 24, 59, 15, 82], ⟨278, true, (155043/500000)⟩⟩, ⟨.polynomial 32, [32, 61, 113, 24, 60, 15, 83], ⟨289, true, (197437/500000)⟩⟩]
def state24 : List Endpoint := [⟨289, true, (197437/500000)⟩, ⟨278, true, (155043/500000)⟩, ⟨168, true, (113431/500000)⟩, ⟨68, true, (101899/1000000)⟩, ⟨789, true, (118897/1000000)⟩, ⟨47, true, (69179/500000)⟩, ⟨689, true, (85529/500000)⟩, ⟨568, true, (541/5000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨289, true, (197437/500000)⟩, ⟨278, true, (155043/500000)⟩, ⟨168, true, (113431/500000)⟩, ⟨68, true, (101899/1000000)⟩, ⟨789, true, (118897/1000000)⟩, ⟨47, true, (69179/500000)⟩, ⟨689, true, (85529/500000)⟩, ⟨246, true, (181297/1000000)⟩, ⟨678, true, (5619/40000)⟩, ⟨469, true, (6201/25000)⟩, ⟨137, true, (72933/500000)⟩, ⟨149, true, (24367/200000)⟩, ⟨127, true, (6413/50000)⟩, ⟨589, true, (1629/12500)⟩, ⟨478, true, (17359/100000)⟩, ⟨48, true, (202969/1000000)⟩, ⟨136, true, (2459/20000)⟩, ⟨236, true, (101953/1000000)⟩, ⟨36, true, (54287/500000)⟩, ⟨158, true, (67159/200000)⟩, ⟨138, true, (87377/200000)⟩, ⟨347, true, (51577/125000)⟩, ⟨59, true, (15243/50000)⟩, ⟨39, true, (248991/500000)⟩, ⟨357, false, (615151/1000000)⟩, ⟨237, true, (31173/100000)⟩, ⟨27, true, (13589/125000)⟩, ⟨67, true, (88057/500000)⟩, ⟨46, true, (112029/500000)⟩, ⟨123, true, (362903/1000000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨236, false, (216673/1000000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨389, false, (137014443127/200000000000)⟩, ⟨139, false, (42838108253/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨235, false, (748909/1000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537293/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (69186715909/200000000000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17508367457/100000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 23, 28, 30, 34, 35, 41, 42, 43, 57, 58, 61, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [18, 28, 66], ⟨34, true, (13301/31250)⟩⟩, ⟨.polynomial 33, [19, 4, 63], ⟨38, true, (303473/1000000)⟩⟩, ⟨.polynomial 34, [7, 76, 58], ⟨14, true, (162179/500000)⟩⟩, ⟨.polynomial 35, [20, 10, 69], ⟨234, true, (301/800)⟩⟩, ⟨.polynomial 77, [21, 73, 66], ⟨238, true, (287953/1000000)⟩⟩, ⟨.polynomial 78, [46, 71, 21], ⟨146, false, (658161/1000000)⟩⟩, ⟨.polynomial 36, [47, 27, 62], ⟨137, false, (73699/200000)⟩⟩, ⟨.polynomial 36, [48, 17, 63], ⟨347, false, (127049/200000)⟩⟩]
def state25 : List Endpoint := [⟨347, false, (127049/200000)⟩, ⟨137, false, (73699/200000)⟩, ⟨146, false, (658161/1000000)⟩, ⟨238, true, (287953/1000000)⟩, ⟨234, true, (301/800)⟩, ⟨14, true, (162179/500000)⟩, ⟨38, true, (303473/1000000)⟩, ⟨34, true, (13301/31250)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 79, [49, 40, 28], ⟨148, false, (343113/500000)⟩⟩, ⟨.polynomial 38, [75, 70, 18], ⟨349, true, (10851/25000)⟩⟩, ⟨.polynomial 39, [26, 72, 12], ⟨138, true, (110703/250000)⟩⟩, ⟨.polynomial 80, [74, 73, 19], ⟨378, true, (13059/40000)⟩⟩, ⟨.polynomial 40, [74, 73, 18], ⟨389, true, (178529/500000)⟩⟩, ⟨.polynomial 41, [69, 27, 65], ⟨148, true, (35959/100000)⟩⟩, ⟨.polynomial 43, [66, 65, 18], ⟨189, true, (304897/1000000)⟩⟩, ⟨.polynomial 89, [44, 50], ⟨126, true, (286039/1000000)⟩⟩]
def state26 : List Endpoint := [⟨126, true, (286039/1000000)⟩, ⟨189, true, (304897/1000000)⟩, ⟨148, true, (35959/100000)⟩, ⟨389, true, (178529/500000)⟩, ⟨378, true, (13059/40000)⟩, ⟨138, true, (110703/250000)⟩, ⟨349, true, (10851/25000)⟩, ⟨148, false, (343113/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 81, [4, 40], ⟨358, true, (65079/500000)⟩⟩, ⟨.polynomial 47, [13], ⟨123, true, (301/800)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [67, 80, 21, 36, 66, 63], ⟨69, false, (177851/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 75, 93, 24, 41, 76, 72], ⟨579, true, (119213/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [1, 70, 93, 47, 96, 50, 77], ⟨457, true, (863/8000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [63, 83, 90, 38, 101, 20, 36], ⟨46, true, (240117/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 3,1, false⟩, [64, 84, 91, 39, 4, 61], ⟨136, false, (284383/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [65, 85, 92, 40, 94, 90, 9], ⟨146, true, (95573/200000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (95573/200000)⟩, ⟨136, false, (284383/1000000)⟩, ⟨46, true, (240117/1000000)⟩, ⟨457, true, (863/8000)⟩, ⟨579, true, (119213/1000000)⟩, ⟨69, false, (177851/250000)⟩, ⟨123, true, (301/800)⟩, ⟨358, true, (65079/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [66, 86, 93, 41, 55, 45, 38], ⟨467, true, (241173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [67, 87, 94, 42, 95, 89, 44], ⟨156, true, (384673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [68, 88, 95, 43, 38, 36, 78], ⟨167, true, (113353/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [69, 89, 96, 44, 28, 15], ⟨678, true, (73509/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [70, 90, 97, 45, 28, 15], ⟨689, true, (173663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [70, 5, 45, 95, 19, 40], ⟨469, true, (125123/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [71, 86, 40, 51, 62, 69], ⟨378, false, (542997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [72, 87, 41, 52, 96, 17], ⟨478, true, (35927/200000)⟩⟩]
def state28 : List Endpoint := [⟨478, true, (35927/200000)⟩, ⟨378, false, (542997/1000000)⟩, ⟨469, true, (125123/500000)⟩, ⟨689, true, (173663/1000000)⟩, ⟨678, true, (73509/500000)⟩, ⟨167, true, (113353/1000000)⟩, ⟨156, true, (384673/1000000)⟩, ⟨467, true, (241173/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [24, 7, 95, 98, 113, 112, 58], ⟨26, true, (107347/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [25, 8, 96, 99, 100, 43], ⟨136, true, (30739/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [72, 85, 94, 44, 17, 53, 47], ⟨578, true, (79047/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [4, 7, 97, 98, 60, 30], ⟨236, true, (25677/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [73, 7, 97, 98, 34, 59], ⟨36, true, (108799/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [31, 10, 12, 93, 117, 115, 4], ⟨27, true, (273/2500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [29, 90, 6, 94, 34, 20, 33], ⟨237, true, (323033/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [30, 91, 7, 95, 80, 104], ⟨347, false, (312291/500000)⟩⟩]
def state29 : List Endpoint := [⟨347, false, (312291/500000)⟩, ⟨237, true, (323033/1000000)⟩, ⟨27, true, (273/2500)⟩, ⟨36, true, (108799/1000000)⟩, ⟨236, true, (25677/250000)⟩, ⟨578, true, (79047/500000)⟩, ⟨136, true, (30739/250000)⟩, ⟨26, true, (107347/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨347, false, (312291/500000)⟩, ⟨237, true, (323033/1000000)⟩, ⟨27, true, (273/2500)⟩, ⟨36, true, (108799/1000000)⟩, ⟨236, true, (25677/250000)⟩, ⟨578, true, (79047/500000)⟩, ⟨136, true, (30739/250000)⟩, ⟨478, true, (35927/200000)⟩, ⟨469, true, (125123/500000)⟩, ⟨689, true, (173663/1000000)⟩, ⟨678, true, (73509/500000)⟩, ⟨167, true, (113353/1000000)⟩, ⟨156, true, (384673/1000000)⟩, ⟨467, true, (241173/1000000)⟩, ⟨146, true, (95573/200000)⟩, ⟨136, false, (284383/1000000)⟩, ⟨46, true, (240117/1000000)⟩, ⟨457, true, (863/8000)⟩, ⟨579, true, (119213/1000000)⟩, ⟨123, true, (301/800)⟩, ⟨126, true, (286039/1000000)⟩, ⟨189, true, (304897/1000000)⟩, ⟨138, true, (110703/250000)⟩, ⟨148, false, (343113/500000)⟩, ⟨137, false, (73699/200000)⟩, ⟨14, true, (162179/500000)⟩, ⟨38, true, (303473/1000000)⟩, ⟨278, true, (155043/500000)⟩, ⟨168, true, (113431/500000)⟩, ⟨789, true, (118897/1000000)⟩, ⟨246, true, (181297/1000000)⟩, ⟨149, true, (24367/200000)⟩, ⟨39, true, (248991/500000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨235, false, (748909/1000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127363/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17508367457/100000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 29, 31, 33, 37, 38, 41, 42, 44, 47, 51, 63, 70, 71, 72, 73, 74, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [23, 52, 7, 56, 66, 22], ⟨137, true, (30813/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [24, 53, 8, 57, 36, 40], ⟨378, false, (536723/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [40, 31, 53, 54, 39, 28, 34], ⟨37, true, (31281/100000)⟩⟩, ⟨.polynomial 51, [6, 19, 68], ⟨34, true, (110479/250000)⟩⟩, ⟨.polynomial 52, [1, 75, 64], ⟨39, true, (49881/100000)⟩⟩, ⟨.polynomial 53, [78, 76, 23], ⟨59, true, (305213/1000000)⟩⟩, ⟨.polynomial 83, [10, 36, 71], ⟨234, true, (75401/200000)⟩⟩, ⟨.polynomial 0, [11, 75, 69], ⟨238, true, (72177/250000)⟩⟩]
def state30 : List Endpoint := [⟨238, true, (72177/250000)⟩, ⟨234, true, (75401/200000)⟩, ⟨59, true, (305213/1000000)⟩, ⟨39, true, (49881/100000)⟩, ⟨34, true, (110479/250000)⟩, ⟨37, true, (31281/100000)⟩, ⟨378, false, (536723/1000000)⟩, ⟨137, true, (30813/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 54, [73, 71, 21], ⟨347, true, (427173/1000000)⟩⟩, ⟨.polynomial 85, [74, 70, 17], ⟨349, true, (218123/500000)⟩⟩, ⟨.polynomial 55, [16, 72, 38], ⟨138, true, (221409/500000)⟩⟩, ⟨.polynomial 56, [10, 71, 62], ⟨139, true, (68013/200000)⟩⟩, ⟨.polynomial 1, [75, 74, 22], ⟨378, true, (166509/500000)⟩⟩, ⟨.polynomial 57, [75, 74, 22], ⟨389, true, (359663/1000000)⟩⟩, ⟨.polynomial 58, [70, 21, 66], ⟨148, true, (73127/200000)⟩⟩, ⟨.polynomial 59, [69, 20, 67], ⟨158, true, (172047/500000)⟩⟩]
def state31 : List Endpoint := [⟨158, true, (172047/500000)⟩, ⟨148, true, (73127/200000)⟩, ⟨389, true, (359663/1000000)⟩, ⟨378, true, (166509/500000)⟩, ⟨139, true, (68013/200000)⟩, ⟨138, true, (221409/500000)⟩, ⟨349, true, (218123/500000)⟩, ⟨347, true, (427173/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 60, [27, 67, 66], ⟨169, true, (299353/1000000)⟩⟩, ⟨.polynomial 90, [13, 80, 14, 82, 17], ⟨36, true, (56189/500000)⟩⟩, ⟨.polynomial 62, [19, 80, 10, 81, 16], ⟨236, true, (52999/500000)⟩⟩, ⟨.polynomial 63, [85, 82, 84, 18, 19], ⟨136, true, (31569/250000)⟩⟩, ⟨.polynomial 9, [16, 5, 45, 84, 61], ⟨48, true, (1371/6250)⟩⟩, ⟨.polynomial 64, [79, 52, 78, 6, 57], ⟨489, true, (18519/125000)⟩⟩, ⟨.polynomial 67, [41, 78, 91, 21, 63], ⟨127, true, (13473/100000)⟩⟩, ⟨.polynomial 12, [89, 76, 11, 82, 63], ⟨149, true, (6151/50000)⟩⟩]
def state32 : List Endpoint := [⟨149, true, (6151/50000)⟩, ⟨127, true, (13473/100000)⟩, ⟨489, true, (18519/125000)⟩, ⟨48, true, (1371/6250)⟩, ⟨136, true, (31569/250000)⟩, ⟨236, true, (52999/500000)⟩, ⟨36, true, (56189/500000)⟩, ⟨169, true, (299353/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 68, [89, 7, 85, 38, 39], ⟨469, true, (31771/125000)⟩⟩, ⟨.polynomial 91, [16, 77, 12, 81, 49], ⟨478, true, (38371/200000)⟩⟩, ⟨.polynomial 87, [94, 13, 53, 88, 68], ⟨678, true, (148529/1000000)⟩⟩, ⟨.polynomial 20, [93, 95, 12, 8, 91, 47, 66], ⟨246, true, (188261/1000000)⟩⟩, ⟨.polynomial 70, [40, 92, 56, 95, 12, 93, 69], ⟨568, true, (110591/1000000)⟩⟩, ⟨.polynomial 88, [57, 19, 50, 94, 12, 93, 70], ⟨689, true, (177509/1000000)⟩⟩, ⟨.polynomial 22, [104, 29, 47, 67, 103, 96, 70], ⟨47, true, (140039/1000000)⟩⟩, ⟨.polynomial 26, [18, 7, 17, 87, 91, 16, 72], ⟨789, true, (24807/200000)⟩⟩]
def state33 : List Endpoint := [⟨789, true, (24807/200000)⟩, ⟨47, true, (140039/1000000)⟩, ⟨689, true, (177509/1000000)⟩, ⟨568, true, (110591/1000000)⟩, ⟨246, true, (188261/1000000)⟩, ⟨678, true, (148529/1000000)⟩, ⟨478, true, (38371/200000)⟩, ⟨469, true, (31771/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨789, true, (24807/200000)⟩, ⟨47, true, (140039/1000000)⟩, ⟨689, true, (177509/1000000)⟩, ⟨568, true, (110591/1000000)⟩, ⟨246, true, (188261/1000000)⟩, ⟨678, true, (148529/1000000)⟩, ⟨478, true, (38371/200000)⟩, ⟨469, true, (31771/125000)⟩, ⟨149, true, (6151/50000)⟩, ⟨127, true, (13473/100000)⟩, ⟨489, true, (18519/125000)⟩, ⟨48, true, (1371/6250)⟩, ⟨136, true, (31569/250000)⟩, ⟨236, true, (52999/500000)⟩, ⟨36, true, (56189/500000)⟩, ⟨389, true, (359663/1000000)⟩, ⟨378, true, (166509/500000)⟩, ⟨138, true, (221409/500000)⟩, ⟨347, true, (427173/1000000)⟩, ⟨234, true, (75401/200000)⟩, ⟨59, true, (305213/1000000)⟩, ⟨39, true, (49881/100000)⟩, ⟨34, true, (110479/250000)⟩, ⟨37, true, (31281/100000)⟩, ⟨378, false, (536723/1000000)⟩, ⟨137, true, (30813/200000)⟩, ⟨347, false, (312291/500000)⟩, ⟨237, true, (323033/1000000)⟩, ⟨27, true, (273/2500)⟩, ⟨146, true, (95573/200000)⟩, ⟨46, true, (240117/1000000)⟩, ⟨457, true, (863/8000)⟩, ⟨123, true, (301/800)⟩, ⟨189, true, (304897/1000000)⟩, ⟨14, true, (162179/500000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨235, false, (748909/1000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨35, true, (537293/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17508367457/100000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 46, 48, 49, 51, 53, 57, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 28, [79, 3, 75, 68, 77, 63, 44], ⟨68, true, (25549/250000)⟩⟩, ⟨.polynomial 29, [68, 69, 70, 64, 33, 57, 46], ⟨168, true, (228761/1000000)⟩⟩, ⟨.polynomial 92, [24, 55, 36, 18, 40, 8, 44], ⟨78, true, (231827/1000000)⟩⟩, ⟨.polynomial 74, [22, 56, 72, 19, 35, 9, 45], ⟨278, true, (32739/100000)⟩⟩, ⟨.polynomial 32, [23, 37, 73, 19, 36, 14, 46], ⟨289, true, (104087/250000)⟩⟩, ⟨.polynomial 75, [19, 35, 71], ⟨34, true, (89099/200000)⟩⟩, ⟨.polynomial 33, [20, 5, 69], ⟨38, true, (153787/500000)⟩⟩, ⟨.polynomial 34, [8, 79, 64], ⟨14, true, (326039/1000000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (326039/1000000)⟩, ⟨38, true, (153787/500000)⟩, ⟨34, true, (89099/200000)⟩, ⟨289, true, (104087/250000)⟩, ⟨278, true, (32739/100000)⟩, ⟨78, true, (231827/1000000)⟩, ⟨168, true, (228761/1000000)⟩, ⟨68, true, (25549/250000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 35, [21, 12, 74], ⟨234, true, (387259/1000000)⟩⟩, ⟨.polynomial 77, [22, 77, 72], ⟨238, true, (145999/500000)⟩⟩, ⟨.polynomial 78, [76, 22, 39], ⟨134, true, (697141/1000000)⟩⟩, ⟨.polynomial 78, [53, 77, 23], ⟨146, false, (130967/200000)⟩⟩, ⟨.polynomial 36, [54, 30, 69], ⟨137, false, (176969/500000)⟩⟩, ⟨.polynomial 79, [55, 50, 30], ⟨148, false, (680293/1000000)⟩⟩, ⟨.polynomial 38, [80, 76, 21], ⟨349, true, (55021/125000)⟩⟩, ⟨.polynomial 39, [27, 78, 13], ⟨138, true, (448037/1000000)⟩⟩]
def state35 : List Endpoint := [⟨138, true, (448037/1000000)⟩, ⟨349, true, (55021/125000)⟩, ⟨148, false, (680293/1000000)⟩, ⟨137, false, (176969/500000)⟩, ⟨146, false, (130967/200000)⟩, ⟨134, true, (697141/1000000)⟩, ⟨238, true, (145999/500000)⟩, ⟨234, true, (387259/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 80, [80, 79, 21], ⟨378, true, (334529/1000000)⟩⟩, ⟨.polynomial 40, [80, 79, 19], ⟨389, true, (363509/1000000)⟩⟩, ⟨.polynomial 41, [75, 24, 71], ⟨148, true, (75571/200000)⟩⟩, ⟨.polynomial 43, [72, 71, 19], ⟨189, true, (62007/200000)⟩⟩, ⟨.polynomial 47, [11], ⟨123, true, (387259/1000000)⟩⟩, ⟨.polynomial 49, [10], ⟨145, false, (302859/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [70, 79, 94, 23, 42, 80, 76], ⟨579, true, (14907/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [66, 86, 91, 36, 101, 17, 34], ⟨46, true, (249297/1000000)⟩⟩]
def state36 : List Endpoint := [⟨46, true, (249297/1000000)⟩, ⟨579, true, (14907/125000)⟩, ⟨145, false, (302859/1000000)⟩, ⟨123, true, (387259/1000000)⟩, ⟨189, true, (62007/200000)⟩, ⟨148, true, (75571/200000)⟩, ⟨389, true, (363509/1000000)⟩, ⟨378, true, (334529/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [67, 87, 92, 37, 52, 47, 21], ⟨67, true, (23563/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [68, 88, 93, 38, 94, 14, 6], ⟨146, true, (488419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [69, 89, 94, 39, 62, 44, 32], ⟨467, true, (63591/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [70, 90, 95, 40, 36, 52, 80], ⟨167, true, (116741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [71, 91, 96, 41, 24, 11], ⟨678, true, (76437/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [72, 92, 97, 42, 24, 11], ⟨689, true, (180113/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [72, 4, 42, 96, 15, 38], ⟨469, true, (259037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [73, 88, 56, 49, 10, 100], ⟨127, true, (135901/1000000)⟩⟩]
def state37 : List Endpoint := [⟨127, true, (135901/1000000)⟩, ⟨469, true, (259037/1000000)⟩, ⟨689, true, (180113/1000000)⟩, ⟨678, true, (76437/500000)⟩, ⟨167, true, (116741/1000000)⟩, ⟨467, true, (63591/250000)⟩, ⟨146, true, (488419/1000000)⟩, ⟨67, true, (23563/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨127, true, (135901/1000000)⟩, ⟨469, true, (259037/1000000)⟩, ⟨689, true, (180113/1000000)⟩, ⟨678, true, (76437/500000)⟩, ⟨167, true, (116741/1000000)⟩, ⟨467, true, (63591/250000)⟩, ⟨146, true, (488419/1000000)⟩, ⟨67, true, (23563/125000)⟩, ⟨46, true, (249297/1000000)⟩, ⟨579, true, (14907/125000)⟩, ⟨145, false, (302859/1000000)⟩, ⟨123, true, (387259/1000000)⟩, ⟨189, true, (62007/200000)⟩, ⟨148, true, (75571/200000)⟩, ⟨138, true, (448037/1000000)⟩, ⟨148, false, (680293/1000000)⟩, ⟨137, false, (176969/500000)⟩, ⟨146, false, (130967/200000)⟩, ⟨134, true, (697141/1000000)⟩, ⟨238, true, (145999/500000)⟩, ⟨234, true, (387259/1000000)⟩, ⟨14, true, (326039/1000000)⟩, ⟨38, true, (153787/500000)⟩, ⟨34, true, (89099/200000)⟩, ⟨278, true, (32739/100000)⟩, ⟨168, true, (228761/1000000)⟩, ⟨789, true, (24807/200000)⟩, ⟨246, true, (188261/1000000)⟩, ⟨149, true, (6151/50000)⟩, ⟨347, true, (427173/1000000)⟩, ⟨39, true, (49881/100000)⟩, ⟨37, true, (31281/100000)⟩, ⟨378, false, (536723/1000000)⟩, ⟨137, true, (30813/200000)⟩, ⟨347, false, (312291/500000)⟩, ⟨237, true, (323033/1000000)⟩, ⟨27, true, (273/2500)⟩, ⟨457, true, (863/8000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 32, 36, 40, 50, 53, 55, 56, 57, 58, 59, 60, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [45, 59, 33, 29, 67, 13], ⟨478, true, (3891/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [35, 6, 67, 69, 79, 78, 37], ⟨26, true, (21533/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [36, 7, 68, 70, 25, 33], ⟨36, true, (112911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [37, 8, 69, 71, 14, 73, 3], ⟨126, true, (149017/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [38, 9, 70, 72, 22, 37], ⟨136, true, (15843/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [37, 8, 70, 71, 40, 24], ⟨236, true, (13321/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [23, 10, 11, 65, 83, 82, 4], ⟨27, true, (109753/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [22, 62, 6, 66, 27, 18, 26], ⟨237, true, (332263/1000000)⟩⟩]
def state38 : List Endpoint := [⟨237, true, (332263/1000000)⟩, ⟨27, true, (109753/1000000)⟩, ⟨236, true, (13321/125000)⟩, ⟨136, true, (15843/125000)⟩, ⟨126, true, (149017/500000)⟩, ⟨36, true, (112911/1000000)⟩, ⟨26, true, (21533/200000)⟩, ⟨478, true, (3891/20000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [23, 63, 7, 67, 53, 75], ⟨347, false, (311203/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [24, 64, 8, 68, 27, 23], ⟨137, true, (19569/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [25, 65, 9, 69, 50, 53], ⟨378, false, (267693/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [53, 37, 65, 66, 52, 33, 41], ⟨37, true, (62699/200000)⟩⟩, ⟨.polynomial 51, [9, 20, 80], ⟨34, true, (56901/125000)⟩⟩, ⟨.polynomial 52, [1, 85, 76], ⟨39, true, (99899/200000)⟩⟩, ⟨.polynomial 53, [88, 86, 23], ⟨59, true, (38157/125000)⟩⟩, ⟨.polynomial 83, [9, 42, 83], ⟨234, true, (387829/1000000)⟩⟩]
def state39 : List Endpoint := [⟨234, true, (387829/1000000)⟩, ⟨59, true, (38157/125000)⟩, ⟨39, true, (99899/200000)⟩, ⟨34, true, (56901/125000)⟩, ⟨37, true, (62699/200000)⟩, ⟨378, false, (267693/500000)⟩, ⟨137, true, (19569/125000)⟩, ⟨347, false, (311203/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 0, [10, 85, 81], ⟨238, true, (36571/125000)⟩⟩, ⟨.polynomial 93, [85, 12, 23], ⟨134, true, (708163/1000000)⟩⟩, ⟨.polynomial 93, [63, 86, 13], ⟨146, false, (654367/1000000)⟩⟩, ⟨.polynomial 54, [87, 85, 24], ⟨347, true, (110091/250000)⟩⟩, ⟨.polynomial 85, [88, 84, 21], ⟨349, true, (445037/1000000)⟩⟩, ⟨.polynomial 55, [16, 86, 46], ⟨138, true, (89701/200000)⟩⟩, ⟨.polynomial 56, [12, 85, 76], ⟨139, true, (42819/125000)⟩⟩, ⟨.polynomial 1, [89, 88, 26], ⟨378, true, (169437/500000)⟩⟩]
def state40 : List Endpoint := [⟨378, true, (169437/500000)⟩, ⟨139, true, (42819/125000)⟩, ⟨138, true, (89701/200000)⟩, ⟨349, true, (445037/1000000)⟩, ⟨347, true, (110091/250000)⟩, ⟨146, false, (654367/1000000)⟩, ⟨134, true, (708163/1000000)⟩, ⟨238, true, (36571/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 57, [89, 88, 26], ⟨389, true, (366113/1000000)⟩⟩, ⟨.polynomial 58, [84, 24, 80], ⟨148, true, (7611/20000)⟩⟩, ⟨.polynomial 60, [30, 80, 79], ⟨169, true, (302741/1000000)⟩⟩, ⟨.polynomial 90, [14, 93, 15, 95, 18], ⟨36, true, (114859/1000000)⟩⟩, ⟨.polynomial 62, [20, 93, 11, 94, 17], ⟨236, true, (108537/1000000)⟩⟩, ⟨.polynomial 63, [11, 95, 97, 19, 20], ⟨136, true, (25841/200000)⟩⟩, ⟨.polynomial 9, [17, 4, 51, 97, 75], ⟨48, true, (116433/500000)⟩⟩, ⟨.polynomial 94, [99, 59, 10, 37, 76], ⟨469, true, (261757/1000000)⟩⟩]
def state41 : List Endpoint := [⟨469, true, (261757/1000000)⟩, ⟨48, true, (116433/500000)⟩, ⟨136, true, (25841/200000)⟩, ⟨236, true, (108537/1000000)⟩, ⟨36, true, (114859/1000000)⟩, ⟨169, true, (302741/1000000)⟩, ⟨148, true, (7611/20000)⟩, ⟨389, true, (366113/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨469, true, (261757/1000000)⟩, ⟨48, true, (116433/500000)⟩, ⟨136, true, (25841/200000)⟩, ⟨236, true, (108537/1000000)⟩, ⟨36, true, (114859/1000000)⟩, ⟨169, true, (302741/1000000)⟩, ⟨148, true, (7611/20000)⟩, ⟨389, true, (366113/1000000)⟩, ⟨378, true, (169437/500000)⟩, ⟨139, true, (42819/125000)⟩, ⟨138, true, (89701/200000)⟩, ⟨349, true, (445037/1000000)⟩, ⟨347, true, (110091/250000)⟩, ⟨146, false, (654367/1000000)⟩, ⟨134, true, (708163/1000000)⟩, ⟨234, true, (387829/1000000)⟩, ⟨59, true, (38157/125000)⟩, ⟨39, true, (99899/200000)⟩, ⟨34, true, (56901/125000)⟩, ⟨37, true, (62699/200000)⟩, ⟨347, false, (311203/500000)⟩, ⟨237, true, (332263/1000000)⟩, ⟨27, true, (109753/1000000)⟩, ⟨126, true, (149017/500000)⟩, ⟨167, true, (116741/1000000)⟩, ⟨146, true, (488419/1000000)⟩, ⟨67, true, (23563/125000)⟩, ⟨46, true, (249297/1000000)⟩, ⟨145, false, (302859/1000000)⟩, ⟨123, true, (387259/1000000)⟩, ⟨189, true, (62007/200000)⟩, ⟨148, false, (680293/1000000)⟩, ⟨137, false, (176969/500000)⟩, ⟨14, true, (326039/1000000)⟩, ⟨278, true, (32739/100000)⟩, ⟨168, true, (228761/1000000)⟩, ⟨149, true, (6151/50000)⟩, ⟨457, true, (863/8000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨14, false, (187911/250000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 25, 28, 36, 38, 39, 40, 42, 43, 44, 47, 48, 53, 56, 57, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [61, 36, 60, 6, 28], ⟨489, true, (154633/1000000)⟩⟩, ⟨.polynomial 95, [71, 25, 24, 60, 14], ⟨127, true, (138211/1000000)⟩⟩, ⟨.polynomial 12, [16, 58, 11, 64, 46], ⟨149, true, (124889/1000000)⟩⟩, ⟨.polynomial 13, [17, 58, 13, 62, 34], ⟨137, true, (158123/1000000)⟩⟩, ⟨.polynomial 91, [16, 59, 12, 63, 36], ⟨478, true, (819/4000)⟩⟩, ⟨.polynomial 87, [74, 13, 39, 70, 51], ⟨678, true, (76939/500000)⟩⟩, ⟨.polynomial 20, [20, 75, 12, 9, 73, 29, 49], ⟨246, true, (97739/500000)⟩⟩, ⟨.polynomial 88, [42, 18, 37, 75, 12, 74, 52], ⟨689, true, (5677/31250)⟩⟩]
def state42 : List Endpoint := [⟨689, true, (5677/31250)⟩, ⟨246, true, (97739/500000)⟩, ⟨678, true, (76939/500000)⟩, ⟨478, true, (819/4000)⟩, ⟨137, true, (158123/1000000)⟩, ⟨149, true, (124889/1000000)⟩, ⟨127, true, (138211/1000000)⟩, ⟨489, true, (154633/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 22, [83, 4, 45, 49, 82, 22, 52], ⟨47, true, (142381/1000000)⟩⟩, ⟨.polynomial 26, [17, 6, 16, 68, 72, 15, 54], ⟨789, true, (127857/1000000)⟩⟩, ⟨.polynomial 96, [88, 68, 28, 79, 87, 75, 57], ⟨68, true, (102957/1000000)⟩⟩, ⟨.polynomial 29, [25, 80, 81, 76, 40, 69, 58], ⟨168, true, (232343/1000000)⟩⟩, ⟨.polynomial 92, [30, 67, 45, 20, 53, 7, 57], ⟨78, true, (120091/500000)⟩⟩, ⟨.polynomial 74, [28, 68, 83, 21, 42, 8, 58], ⟨278, true, (34027/100000)⟩⟩, ⟨.polynomial 32, [29, 44, 84, 21, 43, 13, 59], ⟨289, true, (86221/200000)⟩⟩, ⟨.polynomial 75, [19, 42, 83], ⟨34, true, (114289/250000)⟩⟩]
def state43 : List Endpoint := [⟨34, true, (114289/250000)⟩, ⟨289, true, (86221/200000)⟩, ⟨278, true, (34027/100000)⟩, ⟨78, true, (120091/500000)⟩, ⟨168, true, (232343/1000000)⟩, ⟨68, true, (102957/1000000)⟩, ⟨789, true, (127857/1000000)⟩, ⟨47, true, (142381/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [20, 5, 81], ⟨38, true, (9713/31250)⟩⟩, ⟨.polynomial 34, [8, 90, 76], ⟨14, true, (328381/1000000)⟩⟩, ⟨.polynomial 35, [21, 11, 86], ⟨234, true, (79403/200000)⟩⟩, ⟨.polynomial 77, [22, 88, 84], ⟨238, true, (294537/1000000)⟩⟩, ⟨.polynomial 78, [88, 22, 45], ⟨134, true, (22207/31250)⟩⟩, ⟨.polynomial 78, [66, 89, 23], ⟨146, false, (325953/500000)⟩⟩, ⟨.polynomial 36, [67, 34, 81], ⟨137, false, (340747/1000000)⟩⟩, ⟨.polynomial 79, [68, 63, 33], ⟨148, false, (337303/500000)⟩⟩]
def state44 : List Endpoint := [⟨148, false, (337303/500000)⟩, ⟨137, false, (340747/1000000)⟩, ⟨146, false, (325953/500000)⟩, ⟨134, true, (22207/31250)⟩, ⟨238, true, (294537/1000000)⟩, ⟨234, true, (79403/200000)⟩, ⟨14, true, (328381/1000000)⟩, ⟨38, true, (9713/31250)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 38, [92, 88, 24], ⟨349, true, (447757/1000000)⟩⟩, ⟨.polynomial 39, [27, 90, 13], ⟨138, true, (113637/250000)⟩⟩, ⟨.polynomial 80, [92, 91, 20], ⟨378, true, (169939/500000)⟩⟩, ⟨.polynomial 40, [92, 91, 19], ⟨389, true, (22979/62500)⟩⟩, ⟨.polynomial 41, [87, 23, 83], ⟨148, true, (1563/4000)⟩⟩, ⟨.polynomial 43, [84, 83, 19], ⟨189, true, (313857/1000000)⟩⟩, ⟨.polynomial 47, [11], ⟨123, true, (79403/200000)⟩⟩, ⟨.polynomial 49, [10], ⟨145, false, (9043/31250)⟩⟩]
def state45 : List Endpoint := [⟨145, false, (9043/31250)⟩, ⟨123, true, (79403/200000)⟩, ⟨189, true, (313857/1000000)⟩, ⟨148, true, (1563/4000)⟩, ⟨389, true, (22979/62500)⟩, ⟨378, true, (169939/500000)⟩, ⟨138, true, (113637/250000)⟩, ⟨349, true, (447757/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [84, 97, 21, 36, 83, 80], ⟨69, false, (142263/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [83, 92, 106, 24, 49, 93, 89], ⟨579, true, (59631/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [1, 87, 106, 60, 109, 72, 94], ⟨457, true, (107877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [81, 100, 104, 38, 112, 19, 36], ⟨46, true, (63977/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [82, 101, 105, 39, 58, 55, 23], ⟨67, true, (47991/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [83, 102, 106, 40, 107, 16, 8], ⟨146, true, (62309/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [84, 103, 107, 41, 77, 50, 33], ⟨467, true, (264349/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [85, 104, 108, 42, 37, 35, 94], ⟨167, true, (59241/500000)⟩⟩]
def state46 : List Endpoint := [⟨167, true, (59241/500000)⟩, ⟨467, true, (264349/1000000)⟩, ⟨146, true, (62309/125000)⟩, ⟨67, true, (47991/250000)⟩, ⟨46, true, (63977/250000)⟩, ⟨457, true, (107877/1000000)⟩, ⟨579, true, (59631/500000)⟩, ⟨69, false, (142263/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨167, true, (59241/500000)⟩, ⟨467, true, (264349/1000000)⟩, ⟨146, true, (62309/125000)⟩, ⟨67, true, (47991/250000)⟩, ⟨46, true, (63977/250000)⟩, ⟨457, true, (107877/1000000)⟩, ⟨579, true, (59631/500000)⟩, ⟨145, false, (9043/31250)⟩, ⟨123, true, (79403/200000)⟩, ⟨189, true, (313857/1000000)⟩, ⟨148, true, (1563/4000)⟩, ⟨389, true, (22979/62500)⟩, ⟨378, true, (169939/500000)⟩, ⟨138, true, (113637/250000)⟩, ⟨349, true, (447757/1000000)⟩, ⟨148, false, (337303/500000)⟩, ⟨137, false, (340747/1000000)⟩, ⟨146, false, (325953/500000)⟩, ⟨134, true, (22207/31250)⟩, ⟨238, true, (294537/1000000)⟩, ⟨234, true, (79403/200000)⟩, ⟨14, true, (328381/1000000)⟩, ⟨38, true, (9713/31250)⟩, ⟨34, true, (114289/250000)⟩, ⟨289, true, (86221/200000)⟩, ⟨278, true, (34027/100000)⟩, ⟨168, true, (232343/1000000)⟩, ⟨789, true, (127857/1000000)⟩, ⟨246, true, (97739/500000)⟩, ⟨137, true, (158123/1000000)⟩, ⟨149, true, (124889/1000000)⟩, ⟨136, true, (25841/200000)⟩, ⟨236, true, (108537/1000000)⟩, ⟨347, true, (110091/250000)⟩, ⟨39, true, (99899/200000)⟩, ⟨37, true, (62699/200000)⟩, ⟨347, false, (311203/500000)⟩, ⟨237, true, (332263/1000000)⟩, ⟨27, true, (109753/1000000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 33, 36, 37, 42, 43, 52, 57, 59, 60, 61, 62, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [47, 64, 68, 32, 25, 12], ⟨678, true, (39271/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [48, 65, 69, 33, 25, 12], ⟨689, true, (184481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [48, 4, 33, 69, 16, 32], ⟨469, true, (134313/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [49, 61, 32, 36, 11, 72], ⟨127, true, (69717/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [50, 62, 33, 37, 70, 14], ⟨478, true, (51687/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [41, 6, 70, 72, 82, 81, 43], ⟨26, true, (107799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [42, 7, 71, 73, 29, 41], ⟨36, true, (2303/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [43, 8, 72, 74, 27, 44], ⟨236, true, (13621/125000)⟩⟩]
def state47 : List Endpoint := [⟨236, true, (13621/125000)⟩, ⟨36, true, (2303/20000)⟩, ⟨26, true, (107799/1000000)⟩, ⟨478, true, (51687/250000)⟩, ⟨127, true, (69717/500000)⟩, ⟨469, true, (134313/500000)⟩, ⟨689, true, (184481/1000000)⟩, ⟨678, true, (39271/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [44, 9, 73, 75, 16, 77, 4], ⟨126, true, (154141/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [45, 10, 74, 76, 27, 38], ⟨136, true, (8113/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 10, 11, 68, 86, 85, 4], ⟨27, true, (110067/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [26, 66, 6, 69, 31, 19, 30], ⟨237, true, (340071/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [27, 67, 7, 70, 58, 78], ⟨347, false, (155071/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [28, 68, 8, 71, 31, 26], ⟨137, true, (40157/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [29, 69, 9, 72, 55, 58], ⟨378, false, (534083/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [58, 42, 69, 70, 57, 37, 49], ⟨37, true, (7851/25000)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (7851/25000)⟩, ⟨378, false, (534083/1000000)⟩, ⟨137, true, (40157/250000)⟩, ⟨347, false, (155071/250000)⟩, ⟨237, true, (340071/1000000)⟩, ⟨27, true, (110067/1000000)⟩, ⟨136, true, (8113/62500)⟩, ⟨126, true, (154141/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 51, [9, 20, 83], ⟨34, true, (232029/500000)⟩⟩, ⟨.polynomial 52, [1, 88, 79], ⟨39, true, (12501/25000)⟩⟩, ⟨.polynomial 53, [91, 89, 24], ⟨59, true, (152631/500000)⟩⟩, ⟨.polynomial 83, [11, 47, 86], ⟨234, true, (198723/500000)⟩⟩, ⟨.polynomial 0, [12, 88, 84], ⟨238, true, (36871/125000)⟩⟩, ⟨.polynomial 93, [88, 11, 23], ⟨134, true, (2254/3125)⟩⟩, ⟨.polynomial 93, [68, 89, 12], ⟨146, false, (651303/1000000)⟩⟩, ⟨.polynomial 54, [90, 88, 24], ⟨347, true, (450349/1000000)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (450349/1000000)⟩, ⟨146, false, (651303/1000000)⟩, ⟨134, true, (2254/3125)⟩, ⟨238, true, (36871/125000)⟩, ⟨234, true, (198723/500000)⟩, ⟨59, true, (152631/500000)⟩, ⟨39, true, (12501/25000)⟩, ⟨34, true, (232029/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 85, [91, 87, 21], ⟨349, true, (227313/500000)⟩⟩, ⟨.polynomial 55, [15, 89, 51], ⟨138, true, (455151/1000000)⟩⟩, ⟨.polynomial 56, [12, 88, 80], ⟨139, true, (86657/250000)⟩⟩, ⟨.polynomial 1, [92, 91, 26], ⟨378, true, (85771/250000)⟩⟩, ⟨.polynomial 57, [92, 91, 26], ⟨389, true, (370481/1000000)⟩⟩, ⟨.polynomial 58, [87, 24, 84], ⟨148, true, (98187/250000)⟩⟩, ⟨.polynomial 60, [30, 84, 83], ⟨169, true, (152241/500000)⟩⟩, ⟨.polynomial 90, [14, 96, 15, 98, 18], ⟨36, true, (116661/1000000)⟩⟩]
def state50 : List Endpoint := [⟨36, true, (116661/1000000)⟩, ⟨169, true, (152241/500000)⟩, ⟨148, true, (98187/250000)⟩, ⟨389, true, (370481/1000000)⟩, ⟨378, true, (85771/250000)⟩, ⟨139, true, (86657/250000)⟩, ⟨138, true, (455151/1000000)⟩, ⟨349, true, (227313/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨36, true, (116661/1000000)⟩, ⟨169, true, (152241/500000)⟩, ⟨148, true, (98187/250000)⟩, ⟨389, true, (370481/1000000)⟩, ⟨378, true, (85771/250000)⟩, ⟨139, true, (86657/250000)⟩, ⟨138, true, (455151/1000000)⟩, ⟨349, true, (227313/500000)⟩, ⟨347, true, (450349/1000000)⟩, ⟨146, false, (651303/1000000)⟩, ⟨134, true, (2254/3125)⟩, ⟨238, true, (36871/125000)⟩, ⟨234, true, (198723/500000)⟩, ⟨59, true, (152631/500000)⟩, ⟨39, true, (12501/25000)⟩, ⟨34, true, (232029/500000)⟩, ⟨37, true, (7851/25000)⟩, ⟨378, false, (534083/1000000)⟩, ⟨137, true, (40157/250000)⟩, ⟨347, false, (155071/250000)⟩, ⟨237, true, (340071/1000000)⟩, ⟨27, true, (110067/1000000)⟩, ⟨126, true, (154141/500000)⟩, ⟨167, true, (59241/500000)⟩, ⟨146, true, (62309/125000)⟩, ⟨67, true, (47991/250000)⟩, ⟨46, true, (63977/250000)⟩, ⟨457, true, (107877/1000000)⟩, ⟨145, false, (9043/31250)⟩, ⟨123, true, (79403/200000)⟩, ⟨189, true, (313857/1000000)⟩, ⟨148, false, (337303/500000)⟩, ⟨137, false, (340747/1000000)⟩, ⟨14, true, (328381/1000000)⟩, ⟨278, true, (34027/100000)⟩, ⟨168, true, (232343/1000000)⟩, ⟨149, true, (124889/1000000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 32, 34, 35, 36, 37, 39, 40, 41, 47, 48, 53, 57, 58, 62, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 62, [20, 62, 11, 63, 17], ⟨236, true, (110579/1000000)⟩⟩, ⟨.polynomial 63, [11, 64, 66, 19, 20], ⟨136, true, (5289/40000)⟩⟩, ⟨.polynomial 9, [17, 4, 35, 66, 46], ⟨48, true, (60861/250000)⟩⟩, ⟨.polynomial 97, [68, 5, 67, 27, 47], ⟨468, true, (4741/50000)⟩⟩, ⟨.polynomial 94, [69, 40, 11, 28, 48], ⟨469, true, (272543/1000000)⟩⟩, ⟨.polynomial 64, [63, 41, 62, 7, 33], ⟨489, true, (83179/500000)⟩⟩, ⟨.polynomial 95, [73, 29, 28, 62, 15], ⟨127, true, (141761/1000000)⟩⟩, ⟨.polynomial 12, [17, 61, 12, 66, 50], ⟨149, true, (63437/500000)⟩⟩]
def state51 : List Endpoint := [⟨149, true, (63437/500000)⟩, ⟨127, true, (141761/1000000)⟩, ⟨489, true, (83179/500000)⟩, ⟨469, true, (272543/1000000)⟩, ⟨468, true, (4741/50000)⟩, ⟨48, true, (60861/250000)⟩, ⟨136, true, (5289/40000)⟩, ⟨236, true, (110579/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 13, [18, 61, 14, 64, 39], ⟨137, true, (8109/50000)⟩⟩, ⟨.polynomial 91, [17, 62, 13, 65, 41], ⟨478, true, (216551/1000000)⟩⟩, ⟨.polynomial 87, [76, 14, 44, 72, 55], ⟨678, true, (6313/40000)⟩⟩, ⟨.polynomial 20, [21, 77, 13, 10, 75, 33, 53], ⟨246, true, (50427/250000)⟩⟩, ⟨.polynomial 88, [47, 19, 42, 77, 13, 76, 56], ⟨689, true, (186629/1000000)⟩⟩, ⟨.polynomial 22, [85, 4, 40, 53, 84, 23, 56], ⟨47, true, (144611/1000000)⟩⟩, ⟨.polynomial 26, [18, 6, 17, 70, 74, 16, 58], ⟨789, true, (131/1000)⟩⟩, ⟨.polynomial 96, [90, 11, 30, 81, 89, 77, 61], ⟨68, true, (26119/250000)⟩⟩]
def state52 : List Endpoint := [⟨68, true, (26119/250000)⟩, ⟨789, true, (131/1000)⟩, ⟨47, true, (144611/1000000)⟩, ⟨689, true, (186629/1000000)⟩, ⟨246, true, (50427/250000)⟩, ⟨678, true, (6313/40000)⟩, ⟨478, true, (216551/1000000)⟩, ⟨137, true, (8109/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 29, [26, 82, 83, 78, 45, 12, 62], ⟨168, true, (7397/31250)⟩⟩, ⟨.polynomial 92, [32, 70, 50, 21, 57, 7, 61], ⟨78, true, (247379/1000000)⟩⟩, ⟨.polynomial 74, [30, 71, 85, 22, 47, 8, 62], ⟨278, true, (175763/500000)⟩⟩, ⟨.polynomial 32, [31, 49, 86, 22, 48, 13, 63], ⟨289, true, (44599/100000)⟩⟩, ⟨.polynomial 75, [20, 46, 85], ⟨34, true, (465569/1000000)⟩⟩, ⟨.polynomial 33, [21, 5, 83], ⟨38, true, (314137/1000000)⟩⟩, ⟨.polynomial 34, [8, 92, 78], ⟨14, true, (330611/1000000)⟩⟩, ⟨.polynomial 35, [22, 11, 88], ⟨234, true, (405287/1000000)⟩⟩]
def state53 : List Endpoint := [⟨234, true, (405287/1000000)⟩, ⟨14, true, (330611/1000000)⟩, ⟨38, true, (314137/1000000)⟩, ⟨34, true, (465569/1000000)⟩, ⟨289, true, (44599/100000)⟩, ⟨278, true, (175763/500000)⟩, ⟨78, true, (247379/1000000)⟩, ⟨168, true, (7397/31250)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 77, [23, 90, 86], ⟨238, true, (296579/1000000)⟩⟩, ⟨.polynomial 78, [90, 23, 49], ⟨134, true, (723697/1000000)⟩⟩, ⟨.polynomial 78, [70, 91, 24], ⟨146, false, (324443/500000)⟩⟩, ⟨.polynomial 36, [71, 35, 83], ⟨137, false, (165381/500000)⟩⟩, ⟨.polynomial 36, [72, 19, 84], ⟨347, false, (618931/1000000)⟩⟩, ⟨.polynomial 79, [73, 68, 35], ⟨148, false, (16699/25000)⟩⟩, ⟨.polynomial 38, [95, 91, 25], ⟨349, true, (458543/1000000)⟩⟩, ⟨.polynomial 39, [29, 93, 14], ⟨138, true, (461929/1000000)⟩⟩]
def state54 : List Endpoint := [⟨138, true, (461929/1000000)⟩, ⟨349, true, (458543/1000000)⟩, ⟨148, false, (16699/25000)⟩, ⟨347, false, (618931/1000000)⟩, ⟨137, false, (165381/500000)⟩, ⟨146, false, (324443/500000)⟩, ⟨134, true, (723697/1000000)⟩, ⟨238, true, (296579/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨138, true, (461929/1000000)⟩, ⟨349, true, (458543/1000000)⟩, ⟨148, false, (16699/25000)⟩, ⟨347, false, (618931/1000000)⟩, ⟨137, false, (165381/500000)⟩, ⟨146, false, (324443/500000)⟩, ⟨134, true, (723697/1000000)⟩, ⟨238, true, (296579/1000000)⟩, ⟨234, true, (405287/1000000)⟩, ⟨14, true, (330611/1000000)⟩, ⟨38, true, (314137/1000000)⟩, ⟨34, true, (465569/1000000)⟩, ⟨289, true, (44599/100000)⟩, ⟨278, true, (175763/500000)⟩, ⟨78, true, (247379/1000000)⟩, ⟨168, true, (7397/31250)⟩, ⟨68, true, (26119/250000)⟩, ⟨789, true, (131/1000)⟩, ⟨689, true, (186629/1000000)⟩, ⟨246, true, (50427/250000)⟩, ⟨678, true, (6313/40000)⟩, ⟨478, true, (216551/1000000)⟩, ⟨137, true, (8109/50000)⟩, ⟨149, true, (63437/500000)⟩, ⟨127, true, (141761/1000000)⟩, ⟨48, true, (60861/250000)⟩, ⟨136, true, (5289/40000)⟩, ⟨236, true, (110579/1000000)⟩, ⟨36, true, (116661/1000000)⟩, ⟨347, true, (450349/1000000)⟩, ⟨59, true, (152631/500000)⟩, ⟨39, true, (12501/25000)⟩, ⟨37, true, (7851/25000)⟩, ⟨237, true, (340071/1000000)⟩, ⟨27, true, (110067/1000000)⟩, ⟨67, true, (47991/250000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 40, 45, 46, 48, 52, 53, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 80, [62, 61, 20], ⟨378, true, (13753/40000)⟩⟩, ⟨.polynomial 40, [62, 61, 19], ⟨389, true, (372629/1000000)⟩⟩, ⟨.polynomial 41, [57, 23, 54], ⟨148, true, (402551/1000000)⟩⟩, ⟨.polynomial 43, [55, 54, 20], ⟨189, true, (317/1000)⟩⟩, ⟨.polynomial 47, [12], ⟨123, true, (405287/1000000)⟩⟩, ⟨.polynomial 49, [11], ⟨145, false, (276303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [55, 67, 22, 34, 54, 52], ⟨69, false, (177797/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [0, 57, 75, 42, 78, 43, 63], ⟨457, true, (107879/1000000)⟩⟩]
def state55 : List Endpoint := [⟨457, true, (107879/1000000)⟩, ⟨69, false, (177797/250000)⟩, ⟨145, false, (276303/1000000)⟩, ⟨123, true, (405287/1000000)⟩, ⟨189, true, (317/1000)⟩, ⟨148, true, (402551/1000000)⟩, ⟨389, true, (372629/1000000)⟩, ⟨378, true, (13753/40000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [52, 69, 73, 35, 81, 19, 33], ⟨46, true, (32631/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [53, 70, 74, 36, 43, 41, 23], ⟨67, true, (194883/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [54, 71, 75, 37, 76, 16, 7], ⟨146, true, (507841/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [55, 72, 76, 38, 48, 40, 32], ⟨467, true, (54601/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [56, 73, 77, 39, 36, 34, 64], ⟨167, true, (120239/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [57, 74, 78, 40, 26, 12], ⟨678, true, (40149/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [58, 75, 79, 41, 26, 12], ⟨689, true, (37813/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [58, 4, 41, 79, 16, 38], ⟨469, true, (279903/1000000)⟩⟩]
def state56 : List Endpoint := [⟨469, true, (279903/1000000)⟩, ⟨689, true, (37813/200000)⟩, ⟨678, true, (40149/250000)⟩, ⟨167, true, (120239/1000000)⟩, ⟨467, true, (54601/200000)⟩, ⟨146, true, (507841/1000000)⟩, ⟨67, true, (194883/1000000)⟩, ⟨46, true, (32631/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [59, 71, 38, 45, 79, 13], ⟨478, true, (54323/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [20, 5, 79, 81, 91, 90, 51], ⟨26, true, (107929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [21, 6, 80, 82, 29, 50], ⟨36, true, (117143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [22, 7, 81, 83, 27, 52], ⟨236, true, (27999/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [23, 8, 82, 84, 26, 42], ⟨136, true, (133111/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [26, 8, 9, 76, 94, 93, 3], ⟨27, true, (27597/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [24, 74, 5, 77, 30, 17, 29], ⟨237, true, (347077/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [25, 75, 6, 78, 29, 23], ⟨137, true, (82537/500000)⟩⟩]
def state57 : List Endpoint := [⟨137, true, (82537/500000)⟩, ⟨237, true, (347077/1000000)⟩, ⟨27, true, (27597/250000)⟩, ⟨136, true, (133111/1000000)⟩, ⟨236, true, (27999/250000)⟩, ⟨36, true, (117143/1000000)⟩, ⟨26, true, (107929/1000000)⟩, ⟨478, true, (54323/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [64, 41, 75, 76, 63, 34, 55], ⟨37, true, (314577/1000000)⟩⟩, ⟨.polynomial 51, [6, 16, 89], ⟨34, true, (471191/1000000)⟩⟩, ⟨.polynomial 52, [1, 94, 85], ⟨39, true, (500577/1000000)⟩⟩, ⟨.polynomial 83, [7, 46, 91], ⟨234, true, (25419/62500)⟩⟩, ⟨.polynomial 93, [92, 7, 17], ⟨134, true, (11468/15625)⟩⟩, ⟨.polynomial 93, [72, 93, 8], ⟨146, false, (81/125)⟩⟩, ⟨.polynomial 84, [73, 6, 85], ⟨347, false, (616037/1000000)⟩⟩, ⟨.polynomial 54, [95, 93, 19], ⟨347, true, (91801/200000)⟩⟩]
def state58 : List Endpoint := [⟨347, true, (91801/200000)⟩, ⟨347, false, (616037/1000000)⟩, ⟨146, false, (81/125)⟩, ⟨134, true, (11468/15625)⟩, ⟨234, true, (25419/62500)⟩, ⟨39, true, (500577/1000000)⟩, ⟨34, true, (471191/1000000)⟩, ⟨37, true, (314577/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨347, true, (91801/200000)⟩, ⟨347, false, (616037/1000000)⟩, ⟨146, false, (81/125)⟩, ⟨134, true, (11468/15625)⟩, ⟨234, true, (25419/62500)⟩, ⟨39, true, (500577/1000000)⟩, ⟨34, true, (471191/1000000)⟩, ⟨37, true, (314577/1000000)⟩, ⟨137, true, (82537/500000)⟩, ⟨237, true, (347077/1000000)⟩, ⟨27, true, (27597/250000)⟩, ⟨136, true, (133111/1000000)⟩, ⟨478, true, (54323/250000)⟩, ⟨469, true, (279903/1000000)⟩, ⟨689, true, (37813/200000)⟩, ⟨678, true, (40149/250000)⟩, ⟨167, true, (120239/1000000)⟩, ⟨146, true, (507841/1000000)⟩, ⟨67, true, (194883/1000000)⟩, ⟨46, true, (32631/125000)⟩, ⟨457, true, (107879/1000000)⟩, ⟨145, false, (276303/1000000)⟩, ⟨123, true, (405287/1000000)⟩, ⟨189, true, (317/1000)⟩, ⟨148, false, (16699/25000)⟩, ⟨137, false, (165381/500000)⟩, ⟨14, true, (330611/1000000)⟩, ⟨278, true, (175763/500000)⟩, ⟨168, true, (7397/31250)⟩, ⟨149, true, (63437/500000)⟩, ⟨59, true, (152631/500000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 34, 36, 41, 45, 47, 55, 62, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 54, [1, 59, 57], ⟨467, false, (430037/1000000)⟩⟩, ⟨.polynomial 85, [60, 56, 14], ⟨349, true, (465903/1000000)⟩⟩, ⟨.polynomial 55, [13, 58, 30], ⟨138, true, (92563/200000)⟩⟩, ⟨.polynomial 56, [11, 57, 49], ⟨139, true, (175537/500000)⟩⟩, ⟨.polynomial 1, [61, 60, 19], ⟨378, true, (86649/250000)⟩⟩, ⟨.polynomial 57, [61, 60, 19], ⟨389, true, (75013/200000)⟩⟩, ⟨.polynomial 58, [56, 18, 53], ⟨148, true, (100823/250000)⟩⟩, ⟨.polynomial 60, [23, 53, 52], ⟨169, true, (306239/1000000)⟩⟩]
def state59 : List Endpoint := [⟨169, true, (306239/1000000)⟩, ⟨148, true, (100823/250000)⟩, ⟨389, true, (75013/200000)⟩, ⟨378, true, (86649/250000)⟩, ⟨139, true, (175537/500000)⟩, ⟨138, true, (92563/200000)⟩, ⟨349, true, (465903/1000000)⟩, ⟨467, false, (430037/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 90, [14, 65, 15, 67, 9], ⟨36, true, (118623/1000000)⟩⟩, ⟨.polynomial 98, [13, 66, 18, 68, 10], ⟨236, true, (56897/500000)⟩⟩, ⟨.polynomial 63, [13, 67, 69, 18, 11], ⟨136, true, (135721/1000000)⟩⟩, ⟨.polynomial 9, [17, 4, 37, 69, 49], ⟨48, true, (25257/100000)⟩⟩, ⟨.polynomial 97, [71, 5, 70, 29, 50], ⟨468, true, (48469/500000)⟩⟩, ⟨.polynomial 94, [72, 42, 11, 30, 51], ⟨469, true, (284179/1000000)⟩⟩, ⟨.polynomial 64, [66, 43, 65, 7, 35], ⟨489, true, (89223/500000)⟩⟩, ⟨.polynomial 66, [37, 32, 76, 4, 53], ⟨126, true, (318887/1000000)⟩⟩]
def state60 : List Endpoint := [⟨126, true, (318887/1000000)⟩, ⟨489, true, (89223/500000)⟩, ⟨469, true, (284179/1000000)⟩, ⟨468, true, (48469/500000)⟩, ⟨48, true, (25257/100000)⟩, ⟨136, true, (135721/1000000)⟩, ⟨236, true, (56897/500000)⟩, ⟨36, true, (118623/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 95, [77, 32, 0, 66, 18], ⟨127, true, (145463/1000000)⟩⟩, ⟨.polynomial 12, [20, 65, 13, 70, 54], ⟨149, true, (64433/500000)⟩⟩, ⟨.polynomial 13, [21, 65, 15, 68, 42], ⟨137, true, (1333/8000)⟩⟩, ⟨.polynomial 99, [78, 35, 76, 36, 18], ⟨136, true, (33957/250000)⟩⟩, ⟨.polynomial 91, [20, 67, 15, 70, 45], ⟨478, true, (226509/1000000)⟩⟩, ⟨.polynomial 87, [81, 16, 48, 77, 60], ⟨678, true, (40309/250000)⟩⟩, ⟨.polynomial 20, [25, 82, 15, 12, 80, 6, 58], ⟨246, true, (104207/500000)⟩⟩, ⟨.polynomial 88, [51, 21, 46, 82, 15, 81, 61], ⟨689, true, (24059/125000)⟩⟩]
def state61 : List Endpoint := [⟨689, true, (24059/125000)⟩, ⟨246, true, (104207/500000)⟩, ⟨678, true, (40309/250000)⟩, ⟨478, true, (226509/1000000)⟩, ⟨136, true, (33957/250000)⟩, ⟨137, true, (1333/8000)⟩, ⟨149, true, (64433/500000)⟩, ⟨127, true, (145463/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 22, [90, 5, 44, 58, 89, 27, 61], ⟨47, true, (73437/500000)⟩⟩, ⟨.polynomial 26, [20, 7, 19, 75, 79, 18, 63], ⟨789, true, (133909/1000000)⟩⟩, ⟨.polynomial 96, [94, 13, 32, 86, 93, 82, 66], ⟨68, true, (1653/15625)⟩⟩, ⟨.polynomial 29, [30, 87, 88, 83, 49, 14, 67], ⟨168, true, (241021/1000000)⟩⟩, ⟨.polynomial 92, [34, 75, 54, 23, 62, 7, 66], ⟨78, true, (3169/12500)⟩⟩, ⟨.polynomial 74, [33, 76, 90, 24, 51, 8, 67], ⟨278, true, (45167/125000)⟩⟩, ⟨.polynomial 32, [34, 53, 91, 24, 52, 15, 68], ⟨289, true, (460773/1000000)⟩⟩, ⟨.polynomial 75, [22, 50, 90], ⟨34, true, (472671/1000000)⟩⟩]
def state62 : List Endpoint := [⟨34, true, (472671/1000000)⟩, ⟨289, true, (460773/1000000)⟩, ⟨278, true, (45167/125000)⟩, ⟨78, true, (3169/12500)⟩, ⟨168, true, (241021/1000000)⟩, ⟨68, true, (1653/15625)⟩, ⟨789, true, (133909/1000000)⟩, ⟨47, true, (73437/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨34, true, (472671/1000000)⟩, ⟨289, true, (460773/1000000)⟩, ⟨278, true, (45167/125000)⟩, ⟨78, true, (3169/12500)⟩, ⟨168, true, (241021/1000000)⟩, ⟨68, true, (1653/15625)⟩, ⟨789, true, (133909/1000000)⟩, ⟨47, true, (73437/500000)⟩, ⟨689, true, (24059/125000)⟩, ⟨246, true, (104207/500000)⟩, ⟨678, true, (40309/250000)⟩, ⟨478, true, (226509/1000000)⟩, ⟨136, true, (33957/250000)⟩, ⟨137, true, (1333/8000)⟩, ⟨149, true, (64433/500000)⟩, ⟨127, true, (145463/1000000)⟩, ⟨469, true, (284179/1000000)⟩, ⟨48, true, (25257/100000)⟩, ⟨236, true, (56897/500000)⟩, ⟨36, true, (118623/1000000)⟩, ⟨138, true, (92563/200000)⟩, ⟨347, true, (91801/200000)⟩, ⟨39, true, (500577/1000000)⟩, ⟨37, true, (314577/1000000)⟩, ⟨237, true, (347077/1000000)⟩, ⟨27, true, (27597/250000)⟩, ⟨146, true, (507841/1000000)⟩, ⟨67, true, (194883/1000000)⟩, ⟨59, true, (152631/500000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨247, true, (22719/100000)⟩, ⟨348, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 22, 23, 29, 32, 37, 39, 41, 42, 49, 50, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 33, [19, 5, 54], ⟨38, true, (63483/200000)⟩⟩, ⟨.polynomial 34, [8, 63, 49], ⟨14, true, (166437/500000)⟩⟩, ⟨.polynomial 35, [20, 11, 59], ⟨234, true, (51901/125000)⟩⟩, ⟨.polynomial 77, [21, 61, 57], ⟨238, true, (149897/500000)⟩⟩, ⟨.polynomial 78, [61, 16, 30], ⟨134, true, (736669/1000000)⟩⟩, ⟨.polynomial 78, [41, 62, 17], ⟨146, false, (645283/1000000)⟩⟩, ⟨.polynomial 36, [42, 27, 54], ⟨137, false, (161053/500000)⟩⟩, ⟨.polynomial 36, [43, 20, 55], ⟨347, false, (307243/500000)⟩⟩]
def state63 : List Endpoint := [⟨347, false, (307243/500000)⟩, ⟨137, false, (161053/500000)⟩, ⟨146, false, (645283/1000000)⟩, ⟨134, true, (736669/1000000)⟩, ⟨238, true, (149897/500000)⟩, ⟨234, true, (51901/125000)⟩, ⟨14, true, (166437/500000)⟩, ⟨38, true, (63483/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 79, [44, 39, 28], ⟨148, false, (82537/125000)⟩⟩, ⟨.polynomial 38, [66, 62, 25], ⟨349, true, (470179/1000000)⟩⟩, ⟨.polynomial 39, [22, 64, 14], ⟨138, true, (469849/1000000)⟩⟩, ⟨.polynomial 80, [66, 65, 21], ⟨378, true, (86809/250000)⟩⟩, ⟨.polynomial 40, [66, 65, 20], ⟨389, true, (47309/125000)⟩⟩, ⟨.polynomial 41, [61, 24, 58], ⟨148, true, (412509/1000000)⟩⟩, ⟨.polynomial 43, [59, 58, 20], ⟨189, true, (319909/1000000)⟩⟩, ⟨.polynomial 47, [12], ⟨123, true, (51901/125000)⟩⟩]
def state64 : List Endpoint := [⟨123, true, (51901/125000)⟩, ⟨189, true, (319909/1000000)⟩, ⟨148, true, (412509/1000000)⟩, ⟨389, true, (47309/125000)⟩, ⟨378, true, (86809/250000)⟩, ⟨138, true, (469849/1000000)⟩, ⟨349, true, (470179/1000000)⟩, ⟨148, false, (82537/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 49, [11], ⟨145, false, (263331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [59, 71, 22, 36, 58, 56], ⟨69, false, (355539/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [0, 61, 79, 45, 82, 47, 67], ⟨457, true, (53941/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [56, 73, 77, 37, 84, 19, 36], ⟨46, true, (66453/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [57, 74, 78, 38, 45, 43, 23], ⟨67, true, (39599/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [58, 75, 79, 39, 80, 16, 7], ⟨146, true, (103239/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [59, 76, 80, 40, 52, 43, 33], ⟨467, true, (140181/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [60, 77, 81, 41, 38, 36, 68], ⟨167, true, (3053/25000)⟩⟩]
def state65 : List Endpoint := [⟨167, true, (3053/25000)⟩, ⟨467, true, (140181/500000)⟩, ⟨146, true, (103239/200000)⟩, ⟨67, true, (39599/200000)⟩, ⟨46, true, (66453/250000)⟩, ⟨457, true, (53941/500000)⟩, ⟨69, false, (355539/500000)⟩, ⟨145, false, (263331/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [61, 78, 82, 42, 26, 12], ⟨678, true, (163649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [62, 79, 83, 43, 26, 12], ⟨689, true, (193829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, true⟩, [62, 4, 38, 83, 58, 24], ⟨16, true, (43297/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [63, 5, 39, 84, 83, 13], ⟨468, true, (12351/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [64, 6, 40, 85, 18, 42], ⟨469, true, (36421/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [21, 6, 84, 86, 29, 52], ⟨36, true, (59573/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [22, 7, 85, 87, 27, 54], ⟨236, true, (14421/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [23, 8, 86, 88, 26, 44], ⟨136, true, (136709/1000000)⟩⟩]
def state66 : List Endpoint := [⟨136, true, (136709/1000000)⟩, ⟨236, true, (14421/125000)⟩, ⟨36, true, (59573/500000)⟩, ⟨469, true, (36421/125000)⟩, ⟨468, true, (12351/125000)⟩, ⟨16, true, (43297/200000)⟩, ⟨689, true, (193829/1000000)⟩, ⟨678, true, (163649/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [26, 8, 9, 80, 30, 5], ⟨17, true, (23549/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [24, 78, 44, 81, 30, 17, 29], ⟨237, true, (355641/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [25, 79, 45, 82, 29, 23], ⟨137, true, (169933/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [68, 41, 79, 80, 67, 34, 57], ⟨37, true, (315107/1000000)⟩⟩, ⟨.polynomial 51, [6, 16, 93], ⟨34, true, (238979/500000)⟩⟩, ⟨.polynomial 52, [1, 98, 89], ⟨39, true, (501107/1000000)⟩⟩, ⟨.polynomial 100, [45, 5, 86], ⟨14, true, (33407/100000)⟩⟩, ⟨.polynomial 83, [8, 48, 96], ⟨234, true, (208391/500000)⟩⟩]
def state67 : List Endpoint := [⟨234, true, (208391/500000)⟩, ⟨14, true, (33407/100000)⟩, ⟨39, true, (501107/1000000)⟩, ⟨34, true, (238979/500000)⟩, ⟨37, true, (315107/1000000)⟩, ⟨137, true, (169933/1000000)⟩, ⟨237, true, (355641/1000000)⟩, ⟨17, true, (23549/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨234, true, (208391/500000)⟩, ⟨14, true, (33407/100000)⟩, ⟨39, true, (501107/1000000)⟩, ⟨34, true, (238979/500000)⟩, ⟨37, true, (315107/1000000)⟩, ⟨137, true, (169933/1000000)⟩, ⟨237, true, (355641/1000000)⟩, ⟨136, true, (136709/1000000)⟩, ⟨469, true, (36421/125000)⟩, ⟨468, true, (12351/125000)⟩, ⟨689, true, (193829/1000000)⟩, ⟨678, true, (163649/1000000)⟩, ⟨167, true, (3053/25000)⟩, ⟨467, true, (140181/500000)⟩, ⟨146, true, (103239/200000)⟩, ⟨67, true, (39599/200000)⟩, ⟨46, true, (66453/250000)⟩, ⟨457, true, (53941/500000)⟩, ⟨145, false, (263331/1000000)⟩, ⟨123, true, (51901/125000)⟩, ⟨189, true, (319909/1000000)⟩, ⟨148, true, (412509/1000000)⟩, ⟨148, false, (82537/125000)⟩, ⟨137, false, (161053/500000)⟩, ⟨278, true, (45167/125000)⟩, ⟨168, true, (241021/1000000)⟩, ⟨149, true, (64433/500000)⟩, ⟨59, true, (152631/500000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 31, 33, 42, 44, 54, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 93, [55, 7, 14], ⟨134, true, (46619/62500)⟩⟩, ⟨.polynomial 93, [35, 56, 8], ⟨146, false, (322201/500000)⟩⟩, ⟨.polynomial 84, [36, 7, 48], ⟨347, false, (305589/500000)⟩⟩, ⟨.polynomial 54, [58, 56, 16], ⟨347, true, (233181/500000)⟩⟩, ⟨.polynomial 54, [1, 59, 57], ⟨467, false, (212589/500000)⟩⟩, ⟨.polynomial 85, [60, 56, 13], ⟨349, true, (59671/125000)⟩⟩, ⟨.polynomial 55, [13, 58, 31], ⟨138, true, (47073/100000)⟩⟩, ⟨.polynomial 56, [12, 57, 49], ⟨139, true, (355933/1000000)⟩⟩]
def state68 : List Endpoint := [⟨139, true, (355933/1000000)⟩, ⟨138, true, (47073/100000)⟩, ⟨349, true, (59671/125000)⟩, ⟨467, false, (212589/500000)⟩, ⟨347, true, (233181/500000)⟩, ⟨347, false, (305589/500000)⟩, ⟨146, false, (322201/500000)⟩, ⟨134, true, (46619/62500)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 1, [61, 60, 19], ⟨378, true, (349649/1000000)⟩⟩, ⟨.polynomial 57, [61, 60, 19], ⟨389, true, (379829/1000000)⟩⟩, ⟨.polynomial 60, [22, 52, 51], ⟨169, true, (7703/25000)⟩⟩, ⟨.polynomial 90, [14, 64, 15, 66, 8], ⟨36, true, (30169/250000)⟩⟩, ⟨.polynomial 98, [12, 65, 18, 67, 9], ⟨236, true, (23507/200000)⟩⟩, ⟨.polynomial 63, [12, 66, 68, 18, 10], ⟨136, true, (69679/500000)⟩⟩, ⟨.polynomial 9, [17, 35, 15, 68, 48], ⟨48, true, (2611/10000)⟩⟩, ⟨.polynomial 94, [70, 41, 9, 29, 49], ⟨469, true, (147807/500000)⟩⟩]
def state69 : List Endpoint := [⟨469, true, (147807/500000)⟩, ⟨48, true, (2611/10000)⟩, ⟨136, true, (69679/500000)⟩, ⟨236, true, (23507/200000)⟩, ⟨36, true, (30169/250000)⟩, ⟨169, true, (7703/25000)⟩, ⟨389, true, (379829/1000000)⟩, ⟨378, true, (349649/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 64, [64, 42, 63, 37, 34], ⟨489, true, (47799/250000)⟩⟩, ⟨.polynomial 101, [47, 31, 18, 3, 51], ⟨16, true, (10901/50000)⟩⟩, ⟨.polynomial 102, [19, 30, 0, 64, 16], ⟨17, true, (94773/1000000)⟩⟩, ⟨.polynomial 66, [38, 33, 76, 5, 53], ⟨126, true, (66171/200000)⟩⟩, ⟨.polynomial 95, [77, 32, 0, 66, 18], ⟨127, true, (14957/100000)⟩⟩, ⟨.polynomial 12, [20, 65, 13, 70, 54], ⟨149, true, (130841/1000000)⟩⟩, ⟨.polynomial 13, [21, 65, 15, 68, 44], ⟨137, true, (171357/1000000)⟩⟩, ⟨.polynomial 99, [78, 35, 76, 37, 18], ⟨136, true, (139619/1000000)⟩⟩]
def state70 : List Endpoint := [⟨136, true, (139619/1000000)⟩, ⟨137, true, (171357/1000000)⟩, ⟨149, true, (130841/1000000)⟩, ⟨127, true, (14957/100000)⟩, ⟨126, true, (66171/200000)⟩, ⟨17, true, (94773/1000000)⟩, ⟨16, true, (10901/50000)⟩, ⟨489, true, (47799/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 91, [20, 67, 15, 70, 47], ⟨478, true, (117801/500000)⟩⟩, ⟨.polynomial 87, [81, 16, 49, 77, 60], ⟨678, true, (82103/500000)⟩⟩, ⟨.polynomial 20, [25, 82, 47, 13, 80, 6, 58], ⟨246, true, (43079/200000)⟩⟩, ⟨.polynomial 88, [52, 21, 47, 82, 16, 81, 61], ⟨689, true, (49611/250000)⟩⟩, ⟨.polynomial 22, [89, 5, 45, 58, 88, 27, 61], ⟨47, true, (74559/500000)⟩⟩, ⟨.polynomial 26, [20, 7, 19, 75, 79, 50, 63], ⟨789, true, (34159/250000)⟩⟩, ⟨.polynomial 96, [93, 39, 33, 86, 92, 82, 66], ⟨68, true, (107021/1000000)⟩⟩, ⟨.polynomial 29, [30, 87, 88, 83, 50, 40, 67], ⟨168, true, (245381/1000000)⟩⟩]
def state71 : List Endpoint := [⟨168, true, (245381/1000000)⟩, ⟨68, true, (107021/1000000)⟩, ⟨789, true, (34159/250000)⟩, ⟨47, true, (74559/500000)⟩, ⟨689, true, (49611/250000)⟩, ⟨246, true, (43079/200000)⟩, ⟨678, true, (82103/500000)⟩, ⟨478, true, (117801/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 74, [32, 75, 89, 23, 51, 7, 66], ⟨278, true, (14847/40000)⟩⟩, ⟨.polynomial 32, [33, 53, 90, 23, 52, 16, 67], ⟨289, true, (19073/40000)⟩⟩, ⟨.polynomial 75, [22, 50, 89], ⟨34, true, (7492/15625)⟩⟩, ⟨.polynomial 33, [23, 4, 87], ⟨38, true, (320697/1000000)⟩⟩, ⟨.polynomial 34, [7, 17, 82], ⟨14, true, (336891/1000000)⟩⟩, ⟨.polynomial 103, [97, 18, 82], ⟨15, true, (280773/1000000)⟩⟩, ⟨.polynomial 35, [25, 11, 93], ⟨234, true, (42593/100000)⟩⟩, ⟨.polynomial 77, [26, 95, 91], ⟨238, true, (60707/200000)⟩⟩]
def state72 : List Endpoint := [⟨238, true, (60707/200000)⟩, ⟨234, true, (42593/100000)⟩, ⟨15, true, (280773/1000000)⟩, ⟨14, true, (336891/1000000)⟩, ⟨38, true, (320697/1000000)⟩, ⟨34, true, (7492/15625)⟩, ⟨289, true, (19073/40000)⟩, ⟨278, true, (14847/40000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨238, true, (60707/200000)⟩, ⟨234, true, (42593/100000)⟩, ⟨15, true, (280773/1000000)⟩, ⟨14, true, (336891/1000000)⟩, ⟨38, true, (320697/1000000)⟩, ⟨34, true, (7492/15625)⟩, ⟨289, true, (19073/40000)⟩, ⟨278, true, (14847/40000)⟩, ⟨168, true, (245381/1000000)⟩, ⟨68, true, (107021/1000000)⟩, ⟨789, true, (34159/250000)⟩, ⟨47, true, (74559/500000)⟩, ⟨689, true, (49611/250000)⟩, ⟨246, true, (43079/200000)⟩, ⟨678, true, (82103/500000)⟩, ⟨478, true, (117801/500000)⟩, ⟨136, true, (139619/1000000)⟩, ⟨137, true, (171357/1000000)⟩, ⟨149, true, (130841/1000000)⟩, ⟨127, true, (14957/100000)⟩, ⟨17, true, (94773/1000000)⟩, ⟨469, true, (147807/500000)⟩, ⟨48, true, (2611/10000)⟩, ⟨236, true, (23507/200000)⟩, ⟨36, true, (30169/250000)⟩, ⟨138, true, (47073/100000)⟩, ⟨347, true, (233181/500000)⟩, ⟨39, true, (501107/1000000)⟩, ⟨37, true, (315107/1000000)⟩, ⟨237, true, (355641/1000000)⟩, ⟨146, true, (103239/200000)⟩, ⟨67, true, (39599/200000)⟩, ⟨59, true, (152631/500000)⟩, ⟨456, true, (120873/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨89, false, (213270096/244140625)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨39, false, (25917669919/31250000000)⟩, ⟨38, false, (264393385033/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 27, 28, 33, 36, 42, 44, 46, 54, 55, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 78, [59, 16, 30], ⟨134, true, (374407/500000)⟩⟩, ⟨.polynomial 78, [39, 60, 17], ⟨146, false, (160373/250000)⟩⟩, ⟨.polynomial 36, [40, 28, 52], ⟨137, false, (314749/1000000)⟩⟩, ⟨.polynomial 36, [41, 20, 53], ⟨347, false, (304877/500000)⟩⟩, ⟨.polynomial 79, [42, 38, 29], ⟨148, false, (652381/1000000)⟩⟩, ⟨.polynomial 38, [64, 60, 26], ⟨349, true, (240807/500000)⟩⟩, ⟨.polynomial 39, [22, 62, 14], ⟨138, true, (239/500)⟩⟩, ⟨.polynomial 80, [64, 63, 21], ⟨378, true, (175103/500000)⟩⟩]
def state73 : List Endpoint := [⟨378, true, (175103/500000)⟩, ⟨138, true, (239/500)⟩, ⟨349, true, (240807/500000)⟩, ⟨148, false, (652381/1000000)⟩, ⟨347, false, (304877/500000)⟩, ⟨137, false, (314749/1000000)⟩, ⟨146, false, (160373/250000)⟩, ⟨134, true, (374407/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 40, [64, 63, 20], ⟨389, true, (96111/250000)⟩⟩, ⟨.polynomial 41, [59, 24, 56], ⟨148, true, (210801/500000)⟩⟩, ⟨.polynomial 43, [57, 56, 20], ⟨189, true, (80659/250000)⟩⟩, ⟨.polynomial 47, [12], ⟨123, true, (42593/100000)⟩⟩, ⟨.polynomial 48, [14], ⟨13, true, (280773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [57, 69, 22, 37, 56, 54], ⟨69, false, (11109/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 63, 34, 78, 80, 76, 75], ⟨247, true, (227201/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [1, 60, 78, 46, 80, 48, 66], ⟨457, true, (26971/250000)⟩⟩]
def state74 : List Endpoint := [⟨457, true, (26971/250000)⟩, ⟨247, true, (227201/1000000)⟩, ⟨69, false, (11109/15625)⟩, ⟨13, true, (280773/1000000)⟩, ⟨123, true, (42593/100000)⟩, ⟨189, true, (80659/250000)⟩, ⟨148, true, (210801/500000)⟩, ⟨389, true, (96111/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [55, 72, 76, 39, 82, 21, 38], ⟨46, true, (135297/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [56, 73, 77, 40, 78, 16, 7], ⟨146, true, (523893/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [57, 74, 78, 41, 3, 44, 33], ⟨467, true, (284889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [58, 75, 79, 42, 38, 36, 66], ⟨167, true, (62081/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [59, 76, 80, 43, 27, 12], ⟨678, true, (166607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [60, 77, 81, 44, 27, 12], ⟨689, true, (39783/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, true⟩, [60, 4, 38, 81, 9, 25], ⟨16, true, (22209/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [61, 5, 39, 82, 81, 13], ⟨468, true, (50297/500000)⟩⟩]
def state75 : List Endpoint := [⟨468, true, (50297/500000)⟩, ⟨16, true, (22209/100000)⟩, ⟨689, true, (39783/200000)⟩, ⟨678, true, (166607/1000000)⟩, ⟨167, true, (62081/500000)⟩, ⟨467, true, (284889/1000000)⟩, ⟨146, true, (523893/1000000)⟩, ⟨46, true, (135297/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [62, 6, 40, 83, 18, 42], ⟨469, true, (302573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [21, 6, 82, 84, 30, 53], ⟨36, true, (15149/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [22, 7, 83, 85, 27, 55], ⟨236, true, (23841/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [23, 8, 84, 86, 26, 44], ⟨136, true, (17543/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [26, 8, 9, 78, 31, 5], ⟨17, true, (97403/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [24, 76, 44, 79, 30, 17, 29], ⟨237, true, (5706/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [25, 77, 45, 80, 29, 23], ⟨137, true, (21861/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [66, 41, 77, 78, 18, 35, 58], ⟨37, true, (316917/1000000)⟩⟩]
def state76 : List Endpoint := [⟨37, true, (316917/1000000)⟩, ⟨137, true, (21861/125000)⟩, ⟨237, true, (5706/15625)⟩, ⟨17, true, (97403/1000000)⟩, ⟨136, true, (17543/125000)⟩, ⟨236, true, (23841/200000)⟩, ⟨36, true, (15149/125000)⟩, ⟨469, true, (302573/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨37, true, (316917/1000000)⟩, ⟨137, true, (21861/125000)⟩, ⟨237, true, (5706/15625)⟩, ⟨17, true, (97403/1000000)⟩, ⟨136, true, (17543/125000)⟩, ⟨236, true, (23841/200000)⟩, ⟨36, true, (15149/125000)⟩, ⟨469, true, (302573/1000000)⟩, ⟨468, true, (50297/500000)⟩, ⟨689, true, (39783/200000)⟩, ⟨678, true, (166607/1000000)⟩, ⟨167, true, (62081/500000)⟩, ⟨467, true, (284889/1000000)⟩, ⟨146, true, (523893/1000000)⟩, ⟨46, true, (135297/500000)⟩, ⟨457, true, (26971/250000)⟩, ⟨13, true, (280773/1000000)⟩, ⟨123, true, (42593/100000)⟩, ⟨189, true, (80659/250000)⟩, ⟨148, true, (210801/500000)⟩, ⟨148, false, (652381/1000000)⟩, ⟨137, false, (314749/1000000)⟩, ⟨278, true, (14847/40000)⟩, ⟨168, true, (245381/1000000)⟩, ⟨47, true, (74559/500000)⟩, ⟨246, true, (43079/200000)⟩, ⟨149, true, (130841/1000000)⟩, ⟨59, true, (152631/500000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (22364560711/125000000000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 27, 29, 39, 40, 43, 45, 50, 64, 66, 67, 68, 69, 70, 71, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 51, [6, 14, 50], ⟨34, true, (242393/500000)⟩⟩, ⟨.polynomial 52, [1, 55, 46], ⟨39, true, (502917/1000000)⟩⟩, ⟨.polynomial 100, [26, 5, 43], ⟨14, true, (339521/1000000)⟩⟩, ⟨.polynomial 83, [8, 28, 53], ⟨234, true, (1069/2500)⟩⟩, ⟨.polynomial 93, [54, 8, 17], ⟨134, true, (757237/1000000)⟩⟩, ⟨.polynomial 93, [37, 55, 9], ⟨146, false, (640767/1000000)⟩⟩, ⟨.polynomial 84, [38, 7, 47], ⟨347, false, (606223/1000000)⟩⟩, ⟨.polynomial 54, [57, 55, 19], ⟨347, true, (470889/1000000)⟩⟩]
def state77 : List Endpoint := [⟨347, true, (470889/1000000)⟩, ⟨347, false, (606223/1000000)⟩, ⟨146, false, (640767/1000000)⟩, ⟨134, true, (757237/1000000)⟩, ⟨234, true, (1069/2500)⟩, ⟨14, true, (339521/1000000)⟩, ⟨39, true, (502917/1000000)⟩, ⟨34, true, (242393/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 54, [1, 58, 56], ⟨467, false, (420223/1000000)⟩⟩, ⟨.polynomial 85, [59, 55, 16], ⟨349, true, (488573/1000000)⟩⟩, ⟨.polynomial 55, [14, 57, 33], ⟨138, true, (19149/40000)⟩⟩, ⟨.polynomial 56, [12, 56, 48], ⟨139, true, (45111/125000)⟩⟩, ⟨.polynomial 1, [60, 59, 22], ⟨378, true, (352607/1000000)⟩⟩, ⟨.polynomial 57, [60, 59, 22], ⟨389, true, (76983/200000)⟩⟩, ⟨.polynomial 60, [25, 51, 50], ⟨169, true, (155081/500000)⟩⟩, ⟨.polynomial 90, [14, 63, 15, 65, 8], ⟨36, true, (30747/250000)⟩⟩]
def state78 : List Endpoint := [⟨36, true, (30747/250000)⟩, ⟨169, true, (155081/500000)⟩, ⟨389, true, (76983/200000)⟩, ⟨378, true, (352607/1000000)⟩, ⟨139, true, (45111/125000)⟩, ⟨138, true, (19149/40000)⟩, ⟨349, true, (488573/1000000)⟩, ⟨467, false, (420223/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 98, [12, 64, 18, 66, 9], ⟨236, true, (6081/50000)⟩⟩, ⟨.polynomial 63, [12, 65, 67, 18, 10], ⟨136, true, (35749/250000)⟩⟩, ⟨.polynomial 9, [17, 37, 15, 67, 50], ⟨48, true, (53989/200000)⟩⟩, ⟨.polynomial 94, [69, 45, 9, 32, 51], ⟨469, true, (306743/1000000)⟩⟩, ⟨.polynomial 101, [36, 33, 17, 2, 52], ⟨16, true, (223821/1000000)⟩⟩, ⟨.polynomial 102, [18, 32, 0, 62, 15], ⟨17, true, (49137/500000)⟩⟩, ⟨.polynomial 66, [39, 35, 74, 4, 54], ⟨126, true, (171587/500000)⟩⟩, ⟨.polynomial 95, [75, 34, 0, 64, 17], ⟨127, true, (153919/1000000)⟩⟩]
def state79 : List Endpoint := [⟨127, true, (153919/1000000)⟩, ⟨126, true, (171587/500000)⟩, ⟨17, true, (49137/500000)⟩, ⟨16, true, (223821/1000000)⟩, ⟨469, true, (306743/1000000)⟩, ⟨48, true, (53989/200000)⟩, ⟨136, true, (35749/250000)⟩, ⟨236, true, (6081/50000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 12, [19, 63, 12, 68, 55], ⟨149, true, (33191/250000)⟩⟩, ⟨.polynomial 13, [20, 63, 14, 66, 45], ⟨137, true, (2753/15625)⟩⟩, ⟨.polynomial 99, [76, 37, 74, 39, 17], ⟨136, true, (143421/1000000)⟩⟩, ⟨.polynomial 91, [19, 65, 14, 68, 48], ⟨478, true, (243321/1000000)⟩⟩, ⟨.polynomial 87, [79, 15, 50, 75, 61], ⟨678, true, (83581/500000)⟩⟩, ⟨.polynomial 20, [24, 80, 48, 12, 78, 6, 59], ⟨246, true, (55657/250000)⟩⟩, ⟨.polynomial 88, [53, 20, 48, 80, 15, 79, 62], ⟨689, true, (102239/500000)⟩⟩, ⟨.polynomial 22, [87, 5, 46, 47, 86, 26, 62], ⟨47, true, (151537/1000000)⟩⟩]
def state80 : List Endpoint := [⟨47, true, (151537/1000000)⟩, ⟨689, true, (102239/500000)⟩, ⟨246, true, (55657/250000)⟩, ⟨678, true, (83581/500000)⟩, ⟨478, true, (243321/1000000)⟩, ⟨136, true, (143421/1000000)⟩, ⟨137, true, (2753/15625)⟩, ⟨149, true, (33191/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨47, true, (151537/1000000)⟩, ⟨689, true, (102239/500000)⟩, ⟨246, true, (55657/250000)⟩, ⟨678, true, (83581/500000)⟩, ⟨478, true, (243321/1000000)⟩, ⟨136, true, (143421/1000000)⟩, ⟨137, true, (2753/15625)⟩, ⟨149, true, (33191/250000)⟩, ⟨127, true, (153919/1000000)⟩, ⟨17, true, (49137/500000)⟩, ⟨469, true, (306743/1000000)⟩, ⟨48, true, (53989/200000)⟩, ⟨236, true, (6081/50000)⟩, ⟨36, true, (30747/250000)⟩, ⟨389, true, (76983/200000)⟩, ⟨378, true, (352607/1000000)⟩, ⟨138, true, (19149/40000)⟩, ⟨347, true, (470889/1000000)⟩, ⟨134, true, (757237/1000000)⟩, ⟨234, true, (1069/2500)⟩, ⟨39, true, (502917/1000000)⟩, ⟨34, true, (242393/500000)⟩, ⟨37, true, (316917/1000000)⟩, ⟨237, true, (5706/15625)⟩, ⟨468, true, (50297/500000)⟩, ⟨146, true, (523893/1000000)⟩, ⟨46, true, (135297/500000)⟩, ⟨123, true, (42593/100000)⟩, ⟨148, true, (210801/500000)⟩, ⟨59, true, (152631/500000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (669643686151/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨57, true, (93/1000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 18, 19, 21, 24, 27, 28, 30, 31, 32, 34, 40, 45, 46, 49, 51, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 26, [15, 7, 14, 43, 47, 28, 34], ⟨789, true, (34841/250000)⟩⟩, ⟨.polynomial 96, [59, 25, 22, 54, 58, 50, 37], ⟨68, true, (108247/1000000)⟩⟩, ⟨.polynomial 29, [20, 55, 56, 51, 29, 26, 38], ⟨168, true, (249779/1000000)⟩⟩, ⟨.polynomial 74, [22, 43, 57, 18, 30, 7, 37], ⟨278, true, (76159/200000)⟩⟩, ⟨.polynomial 75, [17, 30, 56], ⟨34, true, (243291/500000)⟩⟩, ⟨.polynomial 33, [18, 3, 54], ⟨38, true, (64847/200000)⟩⟩, ⟨.polynomial 34, [6, 15, 49], ⟨14, true, (342811/1000000)⟩⟩, ⟨.polynomial 103, [63, 16, 49], ⟨15, true, (142137/500000)⟩⟩]
def state81 : List Endpoint := [⟨15, true, (142137/500000)⟩, ⟨14, true, (342811/1000000)⟩, ⟨38, true, (64847/200000)⟩, ⟨34, true, (243291/500000)⟩, ⟨278, true, (76159/200000)⟩, ⟨168, true, (249779/1000000)⟩, ⟨68, true, (108247/1000000)⟩, ⟨789, true, (34841/250000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 35, [20, 10, 60], ⟨234, true, (6832/15625)⟩⟩, ⟨.polynomial 77, [21, 62, 58], ⟨238, true, (15381/50000)⟩⟩, ⟨.polynomial 78, [62, 15, 35], ⟨134, true, (380157/500000)⟩⟩, ⟨.polynomial 78, [45, 63, 16], ⟨146, false, (63769/100000)⟩⟩, ⟨.polynomial 36, [46, 29, 55], ⟨137, false, (155111/500000)⟩⟩, ⟨.polynomial 36, [47, 19, 56], ⟨347, false, (604919/1000000)⟩⟩, ⟨.polynomial 79, [48, 44, 30], ⟨148, false, (322193/500000)⟩⟩, ⟨.polynomial 38, [67, 63, 25], ⟨349, true, (492743/1000000)⟩⟩]
def state82 : List Endpoint := [⟨349, true, (492743/1000000)⟩, ⟨148, false, (322193/500000)⟩, ⟨347, false, (604919/1000000)⟩, ⟨137, false, (155111/500000)⟩, ⟨146, false, (63769/100000)⟩, ⟨134, true, (380157/500000)⟩, ⟨238, true, (15381/50000)⟩, ⟨234, true, (6832/15625)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 39, [21, 65, 13], ⟨138, true, (2431/5000)⟩⟩, ⟨.polynomial 80, [67, 66, 20], ⟨378, true, (176581/500000)⟩⟩, ⟨.polynomial 40, [67, 66, 19], ⟨389, true, (195239/500000)⟩⟩, ⟨.polynomial 41, [62, 23, 59], ⟨148, true, (429321/1000000)⟩⟩, ⟨.polynomial 43, [60, 59, 19], ⟨189, true, (81341/250000)⟩⟩, ⟨.polynomial 47, [12], ⟨123, true, (6832/15625)⟩⟩, ⟨.polynomial 48, [14], ⟨13, true, (142137/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [60, 65, 32, 79, 80, 78, 77], ⟨247, true, (227223/1000000)⟩⟩]
def state83 : List Endpoint := [⟨247, true, (227223/1000000)⟩, ⟨13, true, (142137/500000)⟩, ⟨123, true, (6832/15625)⟩, ⟨189, true, (81341/250000)⟩, ⟨148, true, (429321/1000000)⟩, ⟨389, true, (195239/500000)⟩, ⟨378, true, (176581/500000)⟩, ⟨138, true, (2431/5000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [59, 73, 77, 36, 81, 19, 35], ⟨46, true, (137887/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [60, 74, 78, 37, 79, 14, 5], ⟨146, true, (265351/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [61, 75, 79, 38, 2, 43, 30], ⟨467, true, (288361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [62, 76, 80, 39, 35, 33, 67], ⟨167, true, (126283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [63, 77, 81, 40, 24, 10], ⟨678, true, (21189/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, true⟩, [63, 3, 34, 81, 6, 22], ⟨16, true, (228839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [64, 4, 35, 82, 81, 10], ⟨468, true, (5107/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [65, 5, 36, 83, 15, 38], ⟨469, true, (156643/500000)⟩⟩]
def state84 : List Endpoint := [⟨469, true, (156643/500000)⟩, ⟨468, true, (5107/50000)⟩, ⟨16, true, (228839/1000000)⟩, ⟨678, true, (21189/125000)⟩, ⟨167, true, (126283/1000000)⟩, ⟨467, true, (288361/1000000)⟩, ⟨146, true, (265351/500000)⟩, ⟨46, true, (137887/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [18, 5, 82, 84, 27, 54], ⟨36, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [19, 6, 83, 85, 24, 56], ⟨236, true, (24673/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [20, 7, 84, 86, 23, 40], ⟨136, true, (71989/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [23, 7, 8, 78, 28, 5], ⟨17, true, (101261/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [21, 76, 40, 79, 27, 14, 26], ⟨237, true, (93819/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [22, 77, 41, 80, 26, 20], ⟨137, true, (179901/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [69, 37, 77, 78, 15, 32, 58], ⟨37, true, (80047/250000)⟩⟩, ⟨.polynomial 51, [6, 14, 91], ⟨34, true, (492303/1000000)⟩⟩]
def state85 : List Endpoint := [⟨34, true, (492303/1000000)⟩, ⟨37, true, (80047/250000)⟩, ⟨137, true, (179901/1000000)⟩, ⟨237, true, (93819/250000)⟩, ⟨17, true, (101261/1000000)⟩, ⟨136, true, (71989/500000)⟩, ⟨236, true, (24673/200000)⟩, ⟨36, true, (123529/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨34, true, (492303/1000000)⟩, ⟨37, true, (80047/250000)⟩, ⟨137, true, (179901/1000000)⟩, ⟨237, true, (93819/250000)⟩, ⟨17, true, (101261/1000000)⟩, ⟨136, true, (71989/500000)⟩, ⟨236, true, (24673/200000)⟩, ⟨469, true, (156643/500000)⟩, ⟨468, true, (5107/50000)⟩, ⟨678, true, (21189/125000)⟩, ⟨167, true, (126283/1000000)⟩, ⟨467, true, (288361/1000000)⟩, ⟨146, true, (265351/500000)⟩, ⟨13, true, (142137/500000)⟩, ⟨123, true, (6832/15625)⟩, ⟨189, true, (81341/250000)⟩, ⟨148, true, (429321/1000000)⟩, ⟨389, true, (195239/500000)⟩, ⟨148, false, (322193/500000)⟩, ⟨137, false, (155111/500000)⟩, ⟨278, true, (76159/200000)⟩, ⟨168, true, (249779/1000000)⟩, ⟨47, true, (151537/1000000)⟩, ⟨246, true, (55657/250000)⟩, ⟨149, true, (33191/250000)⟩, ⟨59, true, (152631/500000)⟩, ⟨348, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (872637/1000000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25177855641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (537293/1000000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨57, true, (93/1000)⟩, ⟨24, true, (2191148659/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 25, 27, 36, 37, 40, 42, 47, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 100, [22, 4, 38], ⟨14, true, (172899/500000)⟩⟩, ⟨.polynomial 83, [7, 24, 48], ⟨234, true, (438993/1000000)⟩⟩, ⟨.polynomial 93, [49, 7, 14], ⟨134, true, (2399/3125)⟩⟩, ⟨.polynomial 93, [32, 50, 8], ⟨146, false, (637133/1000000)⟩⟩, ⟨.polynomial 84, [33, 6, 42], ⟨347, false, (60121/100000)⟩⟩, ⟨.polynomial 54, [52, 50, 16], ⟨347, true, (474361/1000000)⟩⟩, ⟨.polynomial 54, [1, 53, 51], ⟨467, false, (41521/100000)⟩⟩, ⟨.polynomial 85, [54, 50, 14], ⟨349, true, (249643/500000)⟩⟩]
def state86 : List Endpoint := [⟨349, true, (249643/500000)⟩, ⟨467, false, (41521/100000)⟩, ⟨347, true, (474361/1000000)⟩, ⟨347, false, (60121/100000)⟩, ⟨146, false, (637133/1000000)⟩, ⟨134, true, (2399/3125)⟩, ⟨234, true, (438993/1000000)⟩, ⟨14, true, (172899/500000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 55, [13, 52, 29], ⟨138, true, (486757/1000000)⟩⟩, ⟨.polynomial 56, [11, 51, 43], ⟨139, true, (365901/1000000)⟩⟩, ⟨.polynomial 1, [55, 54, 19], ⟨378, true, (44439/125000)⟩⟩, ⟨.polynomial 60, [21, 45, 44], ⟨169, true, (312283/1000000)⟩⟩, ⟨.polynomial 90, [12, 57, 13, 59, 7], ⟨36, true, (62841/500000)⟩⟩, ⟨.polynomial 98, [11, 58, 16, 60, 8], ⟨236, true, (125957/1000000)⟩⟩, ⟨.polynomial 63, [11, 59, 61, 16, 9], ⟨136, true, (146579/1000000)⟩⟩, ⟨.polynomial 10, [13, 31, 64, 61, 44], ⟨248, true, (34097/125000)⟩⟩]
def state87 : List Endpoint := [⟨248, true, (34097/125000)⟩, ⟨136, true, (146579/1000000)⟩, ⟨236, true, (125957/1000000)⟩, ⟨36, true, (62841/500000)⟩, ⟨169, true, (312283/1000000)⟩, ⟨378, true, (44439/125000)⟩, ⟨139, true, (365901/1000000)⟩, ⟨138, true, (486757/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 94, [63, 40, 8, 28, 45], ⟨469, true, (158629/500000)⟩⟩, ⟨.polynomial 101, [30, 29, 16, 2, 46], ⟨16, true, (115289/500000)⟩⟩, ⟨.polynomial 102, [17, 28, 0, 56, 14], ⟨17, true, (20439/200000)⟩⟩, ⟨.polynomial 66, [33, 31, 68, 4, 48], ⟨126, true, (177783/500000)⟩⟩, ⟨.polynomial 95, [69, 30, 0, 58, 16], ⟨127, true, (79197/500000)⟩⟩, ⟨.polynomial 12, [18, 57, 11, 62, 49], ⟨149, true, (673/5000)⟩⟩, ⟨.polynomial 13, [19, 57, 13, 60, 40], ⟨137, true, (45261/250000)⟩⟩, ⟨.polynomial 99, [70, 33, 68, 35, 16], ⟨136, true, (147153/1000000)⟩⟩]
def state88 : List Endpoint := [⟨136, true, (147153/1000000)⟩, ⟨137, true, (45261/250000)⟩, ⟨149, true, (673/5000)⟩, ⟨127, true, (79197/500000)⟩, ⟨126, true, (177783/500000)⟩, ⟨17, true, (20439/200000)⟩, ⟨16, true, (115289/500000)⟩, ⟨469, true, (158629/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 91, [18, 59, 13, 62, 43], ⟨478, true, (248783/1000000)⟩⟩, ⟨.polynomial 87, [73, 14, 45, 69, 55], ⟨678, true, (34011/200000)⟩⟩, ⟨.polynomial 20, [23, 74, 42, 12, 72, 6, 53], ⟨246, true, (45953/200000)⟩⟩, ⟨.polynomial 88, [48, 19, 42, 74, 15, 73, 56], ⟨689, true, (210513/1000000)⟩⟩, ⟨.polynomial 26, [17, 6, 45, 66, 70, 44, 57], ⟨789, true, (28393/200000)⟩⟩, ⟨.polynomial 96, [82, 37, 29, 77, 81, 73, 60], ⟨68, true, (109537/1000000)⟩⟩, ⟨.polynomial 74, [28, 65, 79, 19, 44, 5, 59], ⟨278, true, (97419/250000)⟩⟩, ⟨.polynomial 33, [18, 1, 75], ⟨38, true, (328219/1000000)⟩⟩]
def state89 : List Endpoint := [⟨38, true, (328219/1000000)⟩, ⟨278, true, (97419/250000)⟩, ⟨68, true, (109537/1000000)⟩, ⟨789, true, (28393/200000)⟩, ⟨689, true, (210513/1000000)⟩, ⟨246, true, (45953/200000)⟩, ⟨678, true, (34011/200000)⟩, ⟨478, true, (248783/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨38, true, (328219/1000000)⟩, ⟨278, true, (97419/250000)⟩, ⟨789, true, (28393/200000)⟩, ⟨689, true, (210513/1000000)⟩, ⟨246, true, (45953/200000)⟩, ⟨678, true, (34011/200000)⟩, ⟨478, true, (248783/1000000)⟩, ⟨136, true, (147153/1000000)⟩, ⟨137, true, (45261/250000)⟩, ⟨149, true, (673/5000)⟩, ⟨127, true, (79197/500000)⟩, ⟨17, true, (20439/200000)⟩, ⟨469, true, (158629/500000)⟩, ⟨248, true, (34097/125000)⟩, ⟨236, true, (125957/1000000)⟩, ⟨138, true, (486757/1000000)⟩, ⟨347, true, (474361/1000000)⟩, ⟨134, true, (2399/3125)⟩, ⟨237, true, (93819/250000)⟩, ⟨146, true, (265351/500000)⟩, ⟨123, true, (6832/15625)⟩, ⟨59, true, (152631/500000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (174822144359/200000000000)⟩, ⟨238, false, (402672642211/1000000000000)⟩, ⟨234, false, (653525703033/1000000000000)⟩, ⟨15, false, (163978091307/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨245, true, (5603844637/31250000000)⟩, ⟨57, true, (93/1000)⟩, ⟨24, true, (2191148659/12500000000)⟩]
theorem retainChecked90 : references state89 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 23, 26, 29, 35, 44, 46, 57, 58, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 84] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 104, [25, 20, 17], ⟨124, true, (275701/500000)⟩⟩, ⟨.polynomial 35, [15, 5, 39], ⟨234, true, (224361/500000)⟩⟩, ⟨.polynomial 77, [16, 41, 37], ⟨238, true, (311957/1000000)⟩⟩, ⟨.polynomial 78, [41, 10, 22], ⟨134, true, (154171/200000)⟩⟩, ⟨.polynomial 78, [27, 42, 11], ⟨146, false, (316979/500000)⟩⟩, ⟨.polynomial 36, [28, 13, 36], ⟨347, false, (600067/1000000)⟩⟩, ⟨.polynomial 79, [29, 28, 21], ⟨148, false, (318177/500000)⟩⟩, ⟨.polynomial 38, [45, 41, 19], ⟨349, true, (251629/500000)⟩⟩]
def state90 : List Endpoint := [⟨349, true, (251629/500000)⟩, ⟨148, false, (318177/500000)⟩, ⟨347, false, (600067/1000000)⟩, ⟨146, false, (316979/500000)⟩, ⟨134, true, (154171/200000)⟩, ⟨238, true, (311957/1000000)⟩, ⟨234, true, (224361/500000)⟩, ⟨124, true, (275701/500000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 80, [44, 43, 13], ⟨378, true, (71211/200000)⟩⟩, ⟨.polynomial 40, [44, 43, 12], ⟨389, true, (396513/1000000)⟩⟩, ⟨.polynomial 41, [41, 16, 38], ⟨148, true, (434783/1000000)⟩⟩, ⟨.polynomial 43, [39, 38, 13], ⟨189, true, (65593/200000)⟩⟩, ⟨.polynomial 47, [10], ⟨123, true, (224361/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [39, 43, 24, 54, 55, 53, 12], ⟨247, true, (229247/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [38, 49, 53, 28, 13, 10, 3], ⟨146, true, (107867/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [39, 50, 54, 29, 1, 31, 21], ⟨467, true, (4562/15625)⟩⟩]
def state91 : List Endpoint := [⟨467, true, (4562/15625)⟩, ⟨146, true, (107867/200000)⟩, ⟨247, true, (229247/1000000)⟩, ⟨123, true, (224361/500000)⟩, ⟨189, true, (65593/200000)⟩, ⟨148, true, (434783/1000000)⟩, ⟨389, true, (396513/1000000)⟩, ⟨378, true, (71211/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [40, 51, 55, 30, 26, 24, 44], ⟨167, true, (128437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [41, 52, 56, 31, 18, 8], ⟨678, true, (172231/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [41, 3, 25, 56, 41], ⟨346, false, (187623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [42, 4, 26, 57, 56, 8], ⟨468, true, (2591/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [14, 4, 56, 58, 18, 38], ⟨236, true, (25541/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [16, 4, 5, 52, 44, 2], ⟨347, false, (298157/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [15, 50, 28, 53, 20, 9, 19], ⟨237, true, (96353/250000)⟩⟩]
def state92 : List Endpoint := [⟨237, true, (96353/250000)⟩, ⟨347, false, (298157/500000)⟩, ⟨236, true, (25541/200000)⟩, ⟨468, true, (2591/25000)⟩, ⟨346, false, (187623/1000000)⟩, ⟨678, true, (172231/1000000)⟩, ⟨167, true, (128437/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-328219/1000000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-152631/500000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-311957/1000000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-224361/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-224361/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-34097/125000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-396513/1000000),[])]
def factor8 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-251629/500000),[])]
def factor9 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-434783/1000000),[])]
def factor11 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-65593/200000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-673/5000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-25541/200000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-2591/25000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((187623/1000000),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-96353/250000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-71211/200000),[])]
def factor21 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((298157/500000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-172231/1000000),[])]
def factor23 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-107867/200000),[])]
def factor24 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-45953/200000),[])]
def factor26 : Polynomial := [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5]),(-1,[3])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (328219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((328219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (152631/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((152631/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (311957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((311957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (224361/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((224361/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (224361/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((224361/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (34097/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((34097/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨389, true, (396513/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((396513/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (251629/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((251629/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (434783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((434783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (65593/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((65593/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (673/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((673/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (25541/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((25541/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (2591/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((2591/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, false, (187623/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((187623/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (96353/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((96353/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (71211/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((71211/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, false, (298157/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((298157/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (172231/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((172231/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (107867/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((107867/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (45953/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((45953/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((138317/1000000),(3201/10000)), ((128703/1000000),(260781/1000000)), ((703919/1000000),(792341/1000000)), ((850091/1000000),(860907/1000000)), ((93013/125000),(792341/1000000)), ((850091/1000000),(860907/1000000)), ((695141/1000000),(193191/250000)), ((94967/500000),(14437/62500)), ((12631/62500),(419887/1000000)), ((615487/1000000),(774857/1000000)), ((38073/40000),1), ((104137/250000),(54751/125000)), ((128703/1000000),(34393/200000)), ((841939/1000000),1)]

def box0 : Box := [((62089/500000),(467861/1000000)), ((7733/62500),(146223/500000)), ((703919/1000000),(872637/1000000)), ((727839/1000000),(872637/1000000)), ((537293/1000000),(872637/1000000)), ((599167/1000000),(437911/500000)), ((112491/250000),(208417/250000)), ((62089/500000),(462749/1000000)), ((146781/1000000),(68709/125000)), ((109947/250000),(97797/125000)), ((74371/100000),1), ((104137/250000),(537679/1000000)), ((7733/62500),(262047/500000)), ((74371/100000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(207961/1000000)⟩, ⟨1,12,false,(262047/500000)⟩, ⟨2,1,false,(146223/500000)⟩, ⟨2,2,true,(703919/1000000)⟩, ⟨2,11,true,(104137/250000)⟩, ⟨3,3,true,(599167/1000000)⟩, ⟨4,5,true,(599167/1000000)⟩, ⟨5,3,true,(727839/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62089/500000),(467861/1000000)), ((7733/62500),(146223/500000)), ((703919/1000000),(796093/1000000)), ((850091/1000000),(872637/1000000)), ((537293/1000000),(404773/500000)), ((599167/1000000),(437911/500000)), ((112491/250000),(208417/250000)), ((62089/500000),(462749/1000000)), ((146781/1000000),(68709/125000)), ((109947/250000),(97797/125000)), ((38073/40000),1), ((104137/250000),(537679/1000000)), ((7733/62500),(93301/200000)), ((74371/100000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(854599/1000000)⟩, ⟨6,2,false,(796093/1000000)⟩, ⟨6,3,true,(730651/1000000)⟩, ⟨6,10,true,(38073/40000)⟩, ⟨7,12,false,(517131/1000000)⟩, ⟨8,12,false,(93301/200000)⟩, ⟨9,4,false,(404773/500000)⟩, ⟨10,3,true,(850091/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62089/500000),(467861/1000000)), ((7733/62500),(146223/500000)), ((703919/1000000),(796093/1000000)), ((850091/1000000),(872637/1000000)), ((537293/1000000),(404773/500000)), ((599167/1000000),(216099/250000)), ((112491/250000),(193191/250000)), ((94967/500000),(462749/1000000)), ((146781/1000000),(68709/125000)), ((109947/250000),(97797/125000)), ((38073/40000),1), ((104137/250000),(54751/125000)), ((7733/62500),(202393/500000)), ((841939/1000000),1)]
def cutGroup2 : List Cut := [⟨10,11,false,(54751/125000)⟩, ⟨11,13,true,(841939/1000000)⟩, ⟨12,12,false,(202393/500000)⟩, ⟨13,5,false,(218953/250000)⟩, ⟨14,5,false,(216099/250000)⟩, ⟨15,7,true,(94967/500000)⟩, ⟨16,6,false,(101197/125000)⟩, ⟨17,6,false,(193191/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62089/500000),(467861/1000000)), ((7733/62500),(146223/500000)), ((703919/1000000),(796093/1000000)), ((850091/1000000),(872637/1000000)), ((537293/1000000),(404773/500000)), ((599167/1000000),(216099/250000)), ((72219/125000),(193191/250000)), ((94967/500000),(33143/100000)), ((12631/62500),(419887/1000000)), ((286609/500000),(774857/1000000)), ((38073/40000),1), ((104137/250000),(54751/125000)), ((7733/62500),(202393/500000)), ((841939/1000000),1)]
def cutGroup3 : List Cut := [⟨18,6,true,(274681/500000)⟩, ⟨19,9,true,(286609/500000)⟩, ⟨20,8,false,(419887/1000000)⟩, ⟨21,8,true,(12631/62500)⟩, ⟨22,7,false,(83329/200000)⟩, ⟨23,7,false,(33143/100000)⟩, ⟨24,9,false,(774857/1000000)⟩, ⟨25,6,true,(72219/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((138317/1000000),(467861/1000000)), ((7733/62500),(260781/1000000)), ((703919/1000000),(796093/1000000)), ((850091/1000000),(216099/250000)), ((537293/1000000),(796093/1000000)), ((850091/1000000),(216099/250000)), ((695141/1000000),(193191/250000)), ((94967/500000),(14437/62500)), ((12631/62500),(419887/1000000)), ((615487/1000000),(774857/1000000)), ((38073/40000),1), ((104137/250000),(54751/125000)), ((7733/62500),(202393/500000)), ((841939/1000000),1)]
def cutGroup4 : List Cut := [⟨26,1,false,(260781/1000000)⟩, ⟨26,6,true,(695141/1000000)⟩, ⟨26,7,false,(14437/62500)⟩, ⟨27,9,true,(615487/1000000)⟩, ⟨28,3,false,(216099/250000)⟩, ⟨28,5,true,(850091/1000000)⟩, ⟨29,4,false,(796093/1000000)⟩, ⟨30,0,true,(138317/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((138317/1000000),(3201/10000)), ((7733/62500),(260781/1000000)), ((703919/1000000),(792341/1000000)), ((850091/1000000),(860907/1000000)), ((93013/125000),(792341/1000000)), ((850091/1000000),(860907/1000000)), ((695141/1000000),(193191/250000)), ((94967/500000),(14437/62500)), ((12631/62500),(419887/1000000)), ((615487/1000000),(774857/1000000)), ((38073/40000),1), ((104137/250000),(54751/125000)), ((128703/1000000),(34393/200000)), ((841939/1000000),1)]
def cutGroup5 : List Cut := [⟨31,2,false,(792341/1000000)⟩, ⟨32,4,false,(792341/1000000)⟩, ⟨33,3,false,(860907/1000000)⟩, ⟨33,4,true,(93013/125000)⟩, ⟨33,12,false,(34393/200000)⟩, ⟨34,5,false,(860907/1000000)⟩, ⟨35,0,false,(3201/10000)⟩, ⟨35,12,true,(128703/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨36,1,true,(128703/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor37.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor37 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  exact coordinate_false p hbox hs hstate92


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRppmpmppm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmppmp
