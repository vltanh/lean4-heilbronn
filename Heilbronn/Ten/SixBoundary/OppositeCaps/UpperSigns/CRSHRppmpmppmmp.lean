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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmppmm

/-! The scalar contradiction of the CR/SH route Rppmpmppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmppmmp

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((28954234547/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-18142783933/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-35699198317/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((29827621853/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-19783200021/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-90420590693/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((5522059907/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-1725830459/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-27126389231/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-19131/250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-57209338783/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((90548708707/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((63645952183/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-84190557889/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (75511346663/125000000000)⟩, ⟨158, false, (73861735123/100000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨138, false, (132783406229/200000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨349, false, (39940824811/50000000000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨259, false, (89833/125000)⟩, ⟨258, false, (192315337419/250000000000)⟩, ⟨125, false, (50155040327/62500000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨239, false, (89833/125000)⟩, ⟨238, false, (46187547117/125000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨45, false, (4726558149/8000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨25, false, (78692068003/125000000000)⟩, ⟨24, false, (315812216187/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (27537104607/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (94713264827/500000000000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (115969/200000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (27980641521/125000000000)⟩, ⟨24, true, (9831876339/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (75511346663/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((75511346663/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (73861735123/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((73861735123/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (64878463847/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((64878463847/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (161878436099/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((161878436099/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (641746957203/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((641746957203/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (132783406229/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((132783406229/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (171261/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((171261/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (39940824811/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((39940824811/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (172462895393/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((172462895393/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (862359/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((862359/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (821544626781/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((821544626781/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (89833/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((89833/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (192315337419/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((192315337419/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (50155040327/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((50155040327/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (862359/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((862359/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (868639320777/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((868639320777/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (89833/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((89833/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (46187547117/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((46187547117/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (15384889413/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((15384889413/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (802912314451/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((802912314451/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (36160387657/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((36160387657/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (57857617413/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((57857617413/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (337833/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((337833/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (4726558149/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((4726558149/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (101125778473/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((101125778473/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (159723757189/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((159723757189/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (28539195583/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((28539195583/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (240482124759/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((240482124759/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (78692068003/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((78692068003/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (315812216187/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((315812216187/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (27537104607/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-27537104607/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (115969/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-115969/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (28739/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-28739/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (564417/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-564417/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (40693820481/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-40693820481/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (72452558289/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-72452558289/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (94713264827/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-94713264827/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (40276242811/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-40276242811/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (115969/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-115969/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (27980641521/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-27980641521/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (9831876339/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-9831876339/40000000000))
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
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (-1,[127, 45]), (1,[247, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [[(1,[267, 59]), (-1,[679, 25]), (-1,[279, 56]), (-1,[269, 57])]]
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
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (1,[37, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 1 7 0 2 8 9
def clause : Clause := [[(-1,[28, 179]), (-1,[289, 17]), (1,[89, 127]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 2 6 8
def clause : Clause := [[(1,[26, 789]), (-1,[268, 79]), (-1,[68, 279]), (-1,[28, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (1,9,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (1,[126, 468]), (-1,[268, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 5 7 0 2 8 9
def clause : Clause := [[(-1,[28, 579]), (-1,[289, 57]), (1,[89, 257]), (-1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,2,6,9⟩
def clause : Clause := [[(-1,[27, 679]), (-1,[67, 279]), (1,[79, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (-1,[17, 378]), (1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 8 0 3 4 1
def clause : Clause := [[(1,[34, 128]), (-1,[134, 28]), (-1,[14, 238]), (-1,[13, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [[(1,[36, 278]), (-1,[367, 28]), (-1,[67, 238]), (-1,[37, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(1,[237, 189]), (-1,[379, 128]), (-1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 7 8 0 2 1 9
def clause : Clause := [[(-1,[12, 789]), (1,[129, 78]), (-1,[19, 278]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 8 2 3 7 9
def clause : Clause := [[(1,[237, 89]), (-1,[379, 28]), (-1,[279, 38]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [27, 76, 61], ⟨26, false, (58993/200000)⟩⟩, ⟨.polynomial 1, [4, 50, 49], ⟨689, false, (230757/500000)⟩⟩, ⟨.polynomial 2, [98, 86, 95, 92, 30], ⟨13, true, (203/1600)⟩⟩, ⟨.polynomial 3, [96, 68, 94, 70, 32], ⟨128, true, (290393/1000000)⟩⟩, ⟨.polynomial 4, [97, 62, 95, 66, 14], ⟨29, true, (1721/15625)⟩⟩, ⟨.polynomial 5, [95, 59, 93, 62, 30], ⟨358, true, (117723/1000000)⟩⟩, ⟨.polynomial 6, [62, 54, 61, 57, 13], ⟨136, true, (56639/500000)⟩⟩, ⟨.polynomial 7, [97, 45, 89, 60, 28], ⟨357, true, (186407/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (186407/1000000)⟩, ⟨136, true, (56639/500000)⟩, ⟨358, true, (117723/1000000)⟩, ⟨29, true, (1721/15625)⟩, ⟨128, true, (290393/1000000)⟩, ⟨13, true, (203/1600)⟩, ⟨689, false, (230757/500000)⟩, ⟨26, false, (58993/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [89, 50, 88, 51, 31], ⟨589, true, (5047/50000)⟩⟩, ⟨.polynomial 9, [76, 41, 5, 50, 11], ⟨127, true, (30633/250000)⟩⟩, ⟨.polynomial 10, [66, 42, 62, 51, 12], ⟨137, true, (69737/500000)⟩⟩, ⟨.polynomial 11, [87, 71, 86, 72, 9], ⟨26, true, (56221/500000)⟩⟩, ⟨.polynomial 12, [93, 73, 88, 76, 39], ⟨568, true, (24799/200000)⟩⟩, ⟨.polynomial 13, [89, 71, 86, 74, 40], ⟨689, true, (9407/50000)⟩⟩, ⟨.polynomial 14, [79, 5, 72, 57, 26], ⟨489, true, (12051/100000)⟩⟩, ⟨.polynomial 15, [78, 0, 73, 57, 29], ⟨589, true, (14229/125000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (14229/125000)⟩, ⟨489, true, (12051/100000)⟩, ⟨689, true, (9407/50000)⟩, ⟨568, true, (24799/200000)⟩, ⟨26, true, (56221/500000)⟩, ⟨137, true, (69737/500000)⟩, ⟨127, true, (30633/250000)⟩, ⟨589, true, (5047/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [62, 110, 75, 106, 85, 98, 36], ⟨237, true, (174033/1000000)⟩⟩, ⟨.polynomial 17, [84, 99, 58, 111, 7, 103, 38], ⟨247, true, (169353/1000000)⟩⟩, ⟨.polynomial 18, [48, 112, 77, 101, 78, 100, 38], ⟨267, true, (111277/1000000)⟩⟩, ⟨.polynomial 19, [60, 100, 51, 105, 59, 101, 40], ⟨478, true, (67723/500000)⟩⟩, ⟨.polynomial 20, [76, 96, 60, 109, 74, 99, 25], ⟨46, true, (74661/500000)⟩⟩, ⟨.polynomial 21, [78, 9, 107, 92, 111, 87, 46], ⟨256, true, (55603/500000)⟩⟩, ⟨.polynomial 22, [112, 81, 14, 17, 104, 91, 33], ⟨37, true, (139709/1000000)⟩⟩, ⟨.polynomial 23, [109, 12, 67, 20, 105, 79, 29], ⟨47, true, (3811/31250)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (3811/31250)⟩, ⟨37, true, (139709/1000000)⟩, ⟨256, true, (55603/500000)⟩, ⟨46, true, (74661/500000)⟩, ⟨478, true, (67723/500000)⟩, ⟨267, true, (111277/1000000)⟩, ⟨247, true, (169353/1000000)⟩, ⟨237, true, (174033/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [85, 111, 100, 93, 115, 72, 27], ⟨26, true, (24043/200000)⟩⟩, ⟨.polynomial 25, [115, 66, 107, 81, 2, 70, 47], ⟨357, true, (50951/250000)⟩⟩, ⟨.polynomial 26, [0, 66, 73, 71, 20, 67, 34], ⟨578, true, (7699/62500)⟩⟩, ⟨.polynomial 27, [118, 58, 85, 105, 22, 59, 46], ⟨127, true, (62729/500000)⟩⟩, ⟨.polynomial 28, [118, 62, 112, 78, 25, 64, 34], ⟨67, true, (21411/200000)⟩⟩, ⟨.polynomial 29, [96, 105, 114, 90, 122, 68, 58], ⟨168, true, (137877/1000000)⟩⟩, ⟨.polynomial 30, [120, 62, 114, 77, 27, 3, 36], ⟨78, true, (172129/1000000)⟩⟩, ⟨.polynomial 31, [92, 105, 107, 90, 122, 61, 30], ⟨789, true, (14661/100000)⟩⟩]
def state3 : List Endpoint := [⟨789, true, (14661/100000)⟩, ⟨78, true, (172129/1000000)⟩, ⟨168, true, (137877/1000000)⟩, ⟨67, true, (21411/200000)⟩, ⟨127, true, (62729/500000)⟩, ⟨578, true, (7699/62500)⟩, ⟨357, true, (50951/250000)⟩, ⟨26, true, (24043/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨789, true, (14661/100000)⟩, ⟨78, true, (172129/1000000)⟩, ⟨168, true, (137877/1000000)⟩, ⟨67, true, (21411/200000)⟩, ⟨127, true, (62729/500000)⟩, ⟨26, true, (24043/200000)⟩, ⟨47, true, (3811/31250)⟩, ⟨256, true, (55603/500000)⟩, ⟨46, true, (74661/500000)⟩, ⟨478, true, (67723/500000)⟩, ⟨267, true, (111277/1000000)⟩, ⟨247, true, (169353/1000000)⟩, ⟨237, true, (174033/1000000)⟩, ⟨589, true, (14229/125000)⟩, ⟨689, true, (9407/50000)⟩, ⟨568, true, (24799/200000)⟩, ⟨137, true, (69737/500000)⟩, ⟨136, true, (56639/500000)⟩, ⟨29, true, (1721/15625)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨158, false, (73861735123/100000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨125, false, (50155040327/62500000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨239, false, (89833/125000)⟩, ⟨238, false, (46187547117/125000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27537104607/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (115969/200000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (27980641521/125000000000)⟩, ⟨24, true, (9831876339/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 25, 27, 31, 32, 33, 34, 35, 36, 38, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 62, 63, 64, 65, 67, 69, 70, 73, 74, 75, 77, 78, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 97, 98, 99, 100, 102, 103, 104, 106, 108, 109, 110, 112, 113, 114, 116, 118, 120, 121, 122, 124, 125, 126, 127, 128] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [62, 44, 53, 54, 61, 47, 25], ⟨479, true, (26483/250000)⟩⟩, ⟨.polynomial 33, [88, 1, 80, 64, 86, 14, 36], ⟨257, true, (134443/1000000)⟩⟩, ⟨.polynomial 34, [7, 76, 67], ⟨28, true, (61243/200000)⟩⟩, ⟨.polynomial 34, [8, 45, 77], ⟨268, false, (1071/4000)⟩⟩, ⟨.polynomial 35, [10, 80, 54], ⟨14, true, (19247/62500)⟩⟩, ⟨.polynomial 36, [11, 78, 4], ⟨49, true, (80221/250000)⟩⟩, ⟨.polynomial 37, [9, 79, 49], ⟨69, true, (58611/200000)⟩⟩, ⟨.polynomial 38, [8, 80, 7], ⟨89, true, (411739/1000000)⟩⟩]
def state4 : List Endpoint := [⟨89, true, (411739/1000000)⟩, ⟨69, true, (58611/200000)⟩, ⟨49, true, (80221/250000)⟩, ⟨14, true, (19247/62500)⟩, ⟨268, false, (1071/4000)⟩, ⟨28, true, (61243/200000)⟩, ⟨257, true, (134443/1000000)⟩, ⟨479, true, (26483/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [20, 72, 62], ⟨239, true, (360033/1000000)⟩⟩, ⟨.polynomial 40, [20, 73, 8], ⟨249, true, (73657/200000)⟩⟩, ⟨.polynomial 41, [17, 75, 25], ⟨258, true, (328201/1000000)⟩⟩, ⟨.polynomial 42, [21, 75, 54], ⟨269, true, (297277/1000000)⟩⟩, ⟨.polynomial 43, [77, 39, 26], ⟨269, false, (581219/1000000)⟩⟩, ⟨.polynomial 44, [77, 40, 13], ⟨278, false, (622749/1000000)⟩⟩, ⟨.polynomial 45, [40, 30, 64], ⟨347, false, (629841/1000000)⟩⟩, ⟨.polynomial 46, [32, 71, 17], ⟨138, true, (68831/200000)⟩⟩]
def state5 : List Endpoint := [⟨138, true, (68831/200000)⟩, ⟨347, false, (629841/1000000)⟩, ⟨278, false, (622749/1000000)⟩, ⟨269, false, (581219/1000000)⟩, ⟨269, true, (297277/1000000)⟩, ⟨258, true, (328201/1000000)⟩, ⟨249, true, (73657/200000)⟩, ⟨239, true, (360033/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [66, 25, 61], ⟨148, true, (160723/500000)⟩⟩, ⟨.polynomial 48, [62, 61, 17], ⟨189, true, (33261/100000)⟩⟩, ⟨.polynomial 49, [64, 5], ⟨129, true, (24097/200000)⟩⟩, ⟨.polynomial 50, [16, 5], ⟨27, true, (119807/1000000)⟩⟩, ⟨.polynomial 51, [3, 40], ⟨489, true, (131629/1000000)⟩⟩, ⟨.polynomial 52, [3, 43], ⟨149, true, (121669/1000000)⟩⟩, ⟨.polynomial 53, [94], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 54, [103], ⟨13, true, (279/1000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨149, true, (121669/1000000)⟩, ⟨489, true, (131629/1000000)⟩, ⟨27, true, (119807/1000000)⟩, ⟨129, true, (24097/200000)⟩, ⟨189, true, (33261/100000)⟩, ⟨148, true, (160723/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [85], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [67, 90, 99, 30, 66, 60], ⟨69, false, (290351/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [68, 91, 100, 31, 112, 54], ⟨126, false, (121463/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [69, 92, 101, 32, 45, 54], ⟨269, false, (31723/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [70, 93, 102, 33, 109, 97, 80], ⟨456, true, (135317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [71, 94, 103, 34, 23, 19, 8], ⟨469, true, (213983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [72, 95, 104, 35, 108, 19], ⟨568, true, (133509/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [73, 96, 105, 36, 23, 94], ⟨689, true, (213807/1000000)⟩⟩]
def state7 : List Endpoint := [⟨689, true, (213807/1000000)⟩, ⟨568, true, (133509/1000000)⟩, ⟨469, true, (213983/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨269, false, (31723/62500)⟩, ⟨126, false, (121463/250000)⟩, ⟨69, false, (290351/500000)⟩, ⟨145, false, (153/500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [71, 88, 106, 115, 27, 93, 15], ⟨146, true, (381439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [72, 89, 107, 116, 109, 49, 78], ⟨167, true, (101547/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [72, 84, 110, 40, 111, 85, 82], ⟨579, true, (118601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 84, 111, 114, 123, 104, 103], ⟨247, true, (268291/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 85, 112, 115, 44, 7, 3], ⟨467, true, (177129/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [73, 2, 110, 116, 42, 44, 25], ⟨267, true, (71481/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [74, 3, 111, 117, 35, 27, 101], ⟨278, true, (186041/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [75, 4, 112, 118, 113, 8, 7], ⟨678, true, (11893/100000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (11893/100000)⟩, ⟨278, true, (186041/500000)⟩, ⟨267, true, (71481/500000)⟩, ⟨467, true, (177129/1000000)⟩, ⟨247, true, (268291/1000000)⟩, ⟨579, true, (118601/1000000)⟩, ⟨167, true, (101547/1000000)⟩, ⟨146, true, (381439/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [14, 83, 113, 43, 118, 9, 53], ⟨578, true, (156769/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [73, 95, 105, 53, 127, 17, 116], ⟨17, true, (117069/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [71, 91, 46, 40, 108, 94, 25], ⟨478, true, (38207/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,6, true⟩, [15, 86, 107, 5, 15], ⟨267, false, (10049/31250)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [16, 87, 108, 6, 40, 71], ⟨278, false, (148851/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [17, 88, 109, 7, 114, 16, 96], ⟨457, true, (60497/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [18, 89, 110, 8, 109, 14], ⟨789, true, (83167/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 3,8, true⟩, [74, 0, 111, 8, 80, 70], ⟨378, false, (26203/50000)⟩⟩]
def state9 : List Endpoint := [⟨378, false, (26203/50000)⟩, ⟨789, true, (83167/500000)⟩, ⟨457, true, (60497/500000)⟩, ⟨278, false, (148851/250000)⟩, ⟨267, false, (10049/31250)⟩, ⟨478, true, (38207/250000)⟩, ⟨17, true, (117069/1000000)⟩, ⟨578, true, (156769/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨378, false, (26203/50000)⟩, ⟨789, true, (83167/500000)⟩, ⟨457, true, (60497/500000)⟩, ⟨278, false, (148851/250000)⟩, ⟨267, false, (10049/31250)⟩, ⟨478, true, (38207/250000)⟩, ⟨17, true, (117069/1000000)⟩, ⟨578, true, (156769/1000000)⟩, ⟨678, true, (11893/100000)⟩, ⟨467, true, (177129/1000000)⟩, ⟨247, true, (268291/1000000)⟩, ⟨579, true, (118601/1000000)⟩, ⟨167, true, (101547/1000000)⟩, ⟨146, true, (381439/1000000)⟩, ⟨689, true, (213807/1000000)⟩, ⟨568, true, (133509/1000000)⟩, ⟨469, true, (213983/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨269, false, (31723/62500)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨149, true, (121669/1000000)⟩, ⟨27, true, (119807/1000000)⟩, ⟨129, true, (24097/200000)⟩, ⟨138, true, (68831/200000)⟩, ⟨347, false, (629841/1000000)⟩, ⟨239, true, (360033/1000000)⟩, ⟨69, true, (58611/200000)⟩, ⟨14, true, (19247/62500)⟩, ⟨28, true, (61243/200000)⟩, ⟨168, true, (137877/1000000)⟩, ⟨47, true, (3811/31250)⟩, ⟨256, true, (55603/500000)⟩, ⟨137, true, (69737/500000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨158, false, (73861735123/100000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27537104607/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (27980641521/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 32, 33, 39, 41, 43, 45, 50, 54, 55, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 129, 130, 132, 134, 135, 137] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [27, 9, 68, 71, 21, 30, 6], ⟨16, true, (190793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [28, 10, 69, 72, 73, 36], ⟨136, true, (123067/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [2, 10, 69, 70, 95, 26, 33], ⟨26, true, (67797/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [42, 61, 8, 64, 46, 73], ⟨347, false, (601767/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [43, 62, 9, 65, 76, 30], ⟨137, true, (74407/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [43, 63, 12, 65, 95, 26, 94], ⟨37, true, (316879/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [43, 7, 63, 64, 5, 90, 35], ⟨67, true, (6029/40000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [44, 8, 64, 65, 29, 87, 35], ⟨237, true, (46331/250000)⟩⟩]
def state10 : List Endpoint := [⟨237, true, (46331/250000)⟩, ⟨67, true, (6029/40000)⟩, ⟨37, true, (316879/1000000)⟩, ⟨137, true, (74407/500000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨26, true, (67797/500000)⟩, ⟨136, true, (123067/1000000)⟩, ⟨16, true, (190793/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [81, 63], ⟨89, true, (108837/250000)⟩⟩, ⟨.polynomial 0, [6, 93, 84], ⟨28, true, (160797/500000)⟩⟩, ⟨.polynomial 57, [4, 93, 75], ⟨39, true, (502879/1000000)⟩⟩, ⟨.polynomial 58, [44, 17, 72], ⟨14, true, (332021/1000000)⟩⟩, ⟨.polynomial 59, [99, 18, 72], ⟨15, true, (303069/1000000)⟩⟩, ⟨.polynomial 60, [100, 96, 24], ⟨59, true, (304601/1000000)⟩⟩, ⟨.polynomial 61, [7, 97, 70], ⟨69, true, (13469/40000)⟩⟩, ⟨.polynomial 62, [7, 89, 80], ⟨239, true, (92831/250000)⟩⟩]
def state11 : List Endpoint := [⟨239, true, (92831/250000)⟩, ⟨69, true, (13469/40000)⟩, ⟨59, true, (304601/1000000)⟩, ⟨15, true, (303069/1000000)⟩, ⟨14, true, (332021/1000000)⟩, ⟨39, true, (502879/1000000)⟩, ⟨28, true, (160797/500000)⟩, ⟨89, true, (108837/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [50, 91, 31], ⟨258, true, (67543/200000)⟩⟩, ⟨.polynomial 64, [88, 85, 26], ⟨347, true, (363129/1000000)⟩⟩, ⟨.polynomial 65, [89, 84, 34], ⟨349, true, (399983/1000000)⟩⟩, ⟨.polynomial 66, [17, 86, 51], ⟨138, true, (44243/125000)⟩⟩, ⟨.polynomial 67, [88, 87, 28], ⟨378, true, (30493/100000)⟩⟩, ⟨.polynomial 1, [88, 87, 35], ⟨389, true, (399807/1000000)⟩⟩, ⟨.polynomial 68, [83, 27, 80], ⟨148, true, (84707/250000)⟩⟩, ⟨.polynomial 69, [83, 30, 81], ⟨158, true, (342769/1000000)⟩⟩]
def state12 : List Endpoint := [⟨158, true, (342769/1000000)⟩, ⟨148, true, (84707/250000)⟩, ⟨389, true, (399807/1000000)⟩, ⟨378, true, (30493/100000)⟩, ⟨138, true, (44243/125000)⟩, ⟨349, true, (399983/1000000)⟩, ⟨347, true, (363129/1000000)⟩, ⟨258, true, (67543/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [36, 81, 80], ⟨169, true, (287547/1000000)⟩⟩, ⟨.polynomial 3, [116, 101, 15, 103, 70], ⟨24, true, (63131/250000)⟩⟩, ⟨.polynomial 4, [117, 99, 16, 51, 71], ⟨29, true, (5029/40000)⟩⟩, ⟨.polynomial 71, [99, 95, 98, 22, 23], ⟨136, true, (32563/250000)⟩⟩, ⟨.polynomial 72, [91, 51, 90, 5, 48], ⟨489, true, (69977/500000)⟩⟩, ⟨.polynomial 73, [92, 88, 91, 5, 49], ⟨589, true, (132439/1000000)⟩⟩, ⟨.polynomial 10, [102, 88, 10, 91, 69], ⟨137, true, (150217/1000000)⟩⟩, ⟨.polynomial 74, [108, 63, 106, 44, 50], ⟨468, true, (19881/200000)⟩⟩]
def state13 : List Endpoint := [⟨468, true, (19881/200000)⟩, ⟨137, true, (150217/1000000)⟩, ⟨589, true, (132439/1000000)⟩, ⟨489, true, (69977/500000)⟩, ⟨136, true, (32563/250000)⟩, ⟨29, true, (5029/40000)⟩, ⟨24, true, (63131/250000)⟩, ⟨169, true, (287547/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [42, 88, 106, 41, 36], ⟨479, true, (64409/500000)⟩⟩, ⟨.polynomial 12, [119, 108, 117, 16, 88], ⟨568, true, (33837/250000)⟩⟩, ⟨.polynomial 13, [118, 107, 25, 109, 89], ⟨689, true, (54593/250000)⟩⟩, ⟨.polynomial 76, [109, 0, 108, 91, 53], ⟨789, true, (16717/100000)⟩⟩, ⟨.polynomial 16, [101, 128, 110, 126, 20, 123, 86], ⟨237, true, (94437/500000)⟩⟩, ⟨.polynomial 77, [103, 27, 22, 117, 26, 112, 81], ⟨36, true, (125227/1000000)⟩⟩, ⟨.polynomial 23, [126, 7, 40, 59, 125, 110, 80], ⟨47, true, (150121/1000000)⟩⟩, ⟨.polynomial 78, [118, 11, 56, 61, 116, 108, 82], ⟨256, true, (137051/1000000)⟩⟩]
def state14 : List Endpoint := [⟨256, true, (137051/1000000)⟩, ⟨47, true, (150121/1000000)⟩, ⟨36, true, (125227/1000000)⟩, ⟨237, true, (94437/500000)⟩, ⟨789, true, (16717/100000)⟩, ⟨689, true, (54593/250000)⟩, ⟨568, true, (33837/250000)⟩, ⟨479, true, (64409/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨256, true, (137051/1000000)⟩, ⟨47, true, (150121/1000000)⟩, ⟨36, true, (125227/1000000)⟩, ⟨237, true, (94437/500000)⟩, ⟨789, true, (16717/100000)⟩, ⟨568, true, (33837/250000)⟩, ⟨479, true, (64409/500000)⟩, ⟨468, true, (19881/200000)⟩, ⟨137, true, (150217/1000000)⟩, ⟨589, true, (132439/1000000)⟩, ⟨489, true, (69977/500000)⟩, ⟨136, true, (32563/250000)⟩, ⟨29, true, (5029/40000)⟩, ⟨24, true, (63131/250000)⟩, ⟨169, true, (287547/1000000)⟩, ⟨148, true, (84707/250000)⟩, ⟨389, true, (399807/1000000)⟩, ⟨378, true, (30493/100000)⟩, ⟨349, true, (399983/1000000)⟩, ⟨347, true, (363129/1000000)⟩, ⟨239, true, (92831/250000)⟩, ⟨59, true, (304601/1000000)⟩, ⟨15, true, (303069/1000000)⟩, ⟨14, true, (332021/1000000)⟩, ⟨39, true, (502879/1000000)⟩, ⟨28, true, (160797/500000)⟩, ⟨37, true, (316879/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (60497/500000)⟩, ⟨278, false, (148851/250000)⟩, ⟨17, true, (117069/1000000)⟩, ⟨578, true, (156769/1000000)⟩, ⟨467, true, (177129/1000000)⟩, ⟨247, true, (268291/1000000)⟩, ⟨579, true, (118601/1000000)⟩, ⟨167, true, (101547/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨269, false, (31723/62500)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨158, false, (73861735123/100000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27537104607/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 26, 27, 28, 29, 30, 34, 36, 42, 43, 46, 47, 49, 50, 51, 52, 57, 58, 59, 60, 61, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [81, 24, 90, 20, 25, 72, 46], ⟨26, true, (171747/1000000)⟩⟩, ⟨.polynomial 79, [68, 17, 65, 19, 16, 72, 48], ⟨478, true, (33001/200000)⟩⟩, ⟨.polynomial 25, [97, 69, 95, 80, 28, 72, 60], ⟨357, true, (239907/1000000)⟩⟩, ⟨.polynomial 80, [28, 37, 82, 96, 15, 34, 58], ⟨257, true, (38109/250000)⟩⟩, ⟨.polynomial 81, [86, 38, 14, 0, 83, 32, 56], ⟨578, true, (80241/500000)⟩⟩, ⟨.polynomial 27, [30, 68, 84, 35, 17, 69, 60], ⟨127, true, (153001/1000000)⟩⟩, ⟨.polynomial 82, [94, 41, 90, 80, 47, 38, 55], ⟨267, true, (37759/250000)⟩⟩, ⟨.polynomial 83, [85, 97, 30, 80, 47, 14, 67], ⟨168, true, (4819/31250)⟩⟩]
def state15 : List Endpoint := [⟨168, true, (4819/31250)⟩, ⟨267, true, (37759/250000)⟩, ⟨127, true, (153001/1000000)⟩, ⟨578, true, (80241/500000)⟩, ⟨257, true, (38109/250000)⟩, ⟨357, true, (239907/1000000)⟩, ⟨478, true, (33001/200000)⟩, ⟨26, true, (171747/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 30, [103, 72, 30, 25, 48, 3, 56], ⟨78, true, (44637/200000)⟩⟩, ⟨.polynomial 34, [8, 99, 90], ⟨28, true, (357747/1000000)⟩⟩, ⟨.polynomial 34, [9, 71, 100], ⟨268, false, (108109/500000)⟩⟩, ⟨.polynomial 84, [13, 101, 84], ⟨38, true, (311227/1000000)⟩⟩, ⟨.polynomial 35, [13, 42, 79], ⟨14, true, (36019/100000)⟩⟩, ⟨.polynomial 36, [14, 102, 19], ⟨49, true, (371939/1000000)⟩⟩, ⟨.polynomial 38, [5, 103, 18], ⟨89, true, (96671/200000)⟩⟩, ⟨.polynomial 39, [18, 95, 86], ⟨239, true, (187437/500000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (187437/500000)⟩, ⟨89, true, (96671/200000)⟩, ⟨49, true, (371939/1000000)⟩, ⟨14, true, (36019/100000)⟩, ⟨38, true, (311227/1000000)⟩, ⟨268, false, (108109/500000)⟩, ⟨28, true, (357747/1000000)⟩, ⟨78, true, (44637/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [99, 97, 23], ⟨248, true, (57081/200000)⟩⟩, ⟨.polynomial 40, [50, 97, 23], ⟨249, true, (490109/1000000)⟩⟩, ⟨.polynomial 41, [18, 99, 23], ⟨258, true, (365399/1000000)⟩⟩, ⟨.polynomial 42, [12, 99, 81], ⟨269, true, (84259/250000)⟩⟩, ⟨.polynomial 46, [31, 93, 12], ⟨138, true, (18873/50000)⟩⟩, ⟨.polynomial 47, [88, 19, 85], ⟨148, true, (70201/200000)⟩⟩, ⟨.polynomial 49, [36, 59], ⟨129, true, (72439/500000)⟩⟩, ⟨.polynomial 50, [13, 52], ⟨27, true, (149531/1000000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (149531/1000000)⟩, ⟨129, true, (72439/500000)⟩, ⟨148, true, (70201/200000)⟩, ⟨138, true, (18873/50000)⟩, ⟨269, true, (84259/250000)⟩, ⟨258, true, (365399/1000000)⟩, ⟨249, true, (490109/1000000)⟩, ⟨248, true, (57081/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [2, 67], ⟨489, true, (143733/1000000)⟩⟩, ⟨.polynomial 54, [47], ⟨13, true, (303069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [87, 107, 116, 25, 38, 76], ⟨269, false, (100911/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [88, 108, 117, 26, 13, 9, 2], ⟨469, true, (50967/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [89, 109, 118, 27, 120, 9], ⟨568, true, (140701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [90, 110, 119, 28, 14, 108], ⟨689, true, (45531/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [89, 103, 120, 32, 17, 108, 8], ⟨146, true, (415781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [90, 104, 121, 33, 32, 50, 29], ⟨467, true, (38597/200000)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (38597/200000)⟩, ⟨146, true, (415781/1000000)⟩, ⟨689, true, (45531/200000)⟩, ⟨568, true, (140701/1000000)⟩, ⟨469, true, (50967/200000)⟩, ⟨269, false, (100911/200000)⟩, ⟨13, true, (303069/1000000)⟩, ⟨489, true, (143733/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨467, true, (38597/200000)⟩, ⟨146, true, (415781/1000000)⟩, ⟨689, true, (45531/200000)⟩, ⟨568, true, (140701/1000000)⟩, ⟨469, true, (50967/200000)⟩, ⟨269, false, (100911/200000)⟩, ⟨13, true, (303069/1000000)⟩, ⟨27, true, (149531/1000000)⟩, ⟨129, true, (72439/500000)⟩, ⟨148, true, (70201/200000)⟩, ⟨138, true, (18873/50000)⟩, ⟨269, true, (84259/250000)⟩, ⟨258, true, (365399/1000000)⟩, ⟨249, true, (490109/1000000)⟩, ⟨248, true, (57081/200000)⟩, ⟨239, true, (187437/500000)⟩, ⟨14, true, (36019/100000)⟩, ⟨38, true, (311227/1000000)⟩, ⟨268, false, (108109/500000)⟩, ⟨28, true, (357747/1000000)⟩, ⟨78, true, (44637/200000)⟩, ⟨168, true, (4819/31250)⟩, ⟨127, true, (153001/1000000)⟩, ⟨357, true, (239907/1000000)⟩, ⟨26, true, (171747/1000000)⟩, ⟨256, true, (137051/1000000)⟩, ⟨47, true, (150121/1000000)⟩, ⟨479, true, (64409/500000)⟩, ⟨137, true, (150217/1000000)⟩, ⟨589, true, (132439/1000000)⟩, ⟨24, true, (63131/250000)⟩, ⟨59, true, (304601/1000000)⟩, ⟨37, true, (316879/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨17, true, (117069/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨158, false, (73861735123/100000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26, 29, 31, 32, 33, 38, 40, 41, 45, 53, 58, 59, 62, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [55, 64, 34, 26, 31, 65, 62], ⟨579, true, (977/8000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 64, 35, 88, 31, 81, 80], ⟨247, true, (67343/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [55, 1, 85, 89, 26, 27, 13], ⟨267, true, (4413/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [56, 2, 86, 90, 22, 15, 78], ⟨278, true, (413027/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [57, 3, 87, 91, 88, 7, 6], ⟨678, true, (15289/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 78, 83, 87, 12, 37, 31], ⟨67, true, (17491/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [55, 33, 82, 4, 96, 22, 91], ⟨17, true, (60907/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [12, 66, 83, 4, 26, 91, 59], ⟨78, false, (105961/250000)⟩⟩]
def state19 : List Endpoint := [⟨78, false, (105961/250000)⟩, ⟨17, true, (60907/500000)⟩, ⟨67, true, (17491/100000)⟩, ⟨678, true, (15289/125000)⟩, ⟨278, true, (413027/1000000)⟩, ⟨267, true, (4413/25000)⟩, ⟨247, true, (67343/250000)⟩, ⟨579, true, (977/8000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 2,6, true⟩, [13, 67, 84, 5, 13], ⟨267, false, (63711/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [14, 68, 85, 6, 27, 56], ⟨278, false, (73039/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [15, 69, 86, 7, 90, 45, 75], ⟨457, true, (121161/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [16, 70, 87, 8, 24, 15], ⟨479, true, (34327/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [17, 71, 88, 9, 24, 15, 41], ⟨578, true, (176901/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [18, 72, 89, 10, 88, 15], ⟨789, true, (4247/25000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,3, false⟩, [61, 0, 90, 10, 95, 29], ⟨237, true, (7583/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [48, 15, 85, 88, 53, 94, 37], ⟨126, true, (25699/100000)⟩⟩]
def state20 : List Endpoint := [⟨126, true, (25699/100000)⟩, ⟨237, true, (7583/40000)⟩, ⟨789, true, (4247/25000)⟩, ⟨578, true, (176901/1000000)⟩, ⟨479, true, (34327/250000)⟩, ⟨457, true, (121161/1000000)⟩, ⟨278, false, (73039/125000)⟩, ⟨267, false, (63711/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [49, 16, 86, 89, 90, 44], ⟨136, true, (130469/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 80, 45, 40, 89, 83, 26], ⟨478, true, (41321/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [60, 79, 0, 82, 48, 108, 37], ⟨27, true, (153817/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [61, 80, 1, 83, 93, 29], ⟨137, true, (38397/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [61, 81, 7, 83, 109, 26, 37], ⟨37, true, (67789/200000)⟩⟩, ⟨.polynomial 57, [0, 104, 88], ⟨39, true, (104989/200000)⟩⟩, ⟨.polynomial 58, [48, 15, 86], ⟨14, true, (72987/200000)⟩⟩, ⟨.polynomial 59, [110, 16, 86], ⟨15, true, (153907/500000)⟩⟩]
def state21 : List Endpoint := [⟨15, true, (153907/500000)⟩, ⟨14, true, (72987/200000)⟩, ⟨39, true, (104989/200000)⟩, ⟨37, true, (67789/200000)⟩, ⟨137, true, (38397/250000)⟩, ⟨27, true, (153817/1000000)⟩, ⟨478, true, (41321/250000)⟩, ⟨136, true, (130469/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 86, [44, 107, 10], ⟨89, true, (97213/200000)⟩⟩, ⟨.polynomial 62, [10, 101, 92], ⟨239, true, (15023/40000)⟩⟩, ⟨.polynomial 87, [24, 102, 14], ⟨249, true, (3123/6250)⟩⟩, ⟨.polynomial 63, [52, 104, 30], ⟨258, true, (5793/15625)⟩⟩, ⟨.polynomial 88, [12, 105, 49], ⟨128, true, (252099/500000)⟩⟩, ⟨.polynomial 89, [26, 105, 88], ⟨269, true, (9063/25000)⟩⟩, ⟨.polynomial 64, [103, 100, 30], ⟨347, true, (75797/200000)⟩⟩, ⟨.polynomial 65, [104, 99, 35], ⟨349, true, (88167/200000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (88167/200000)⟩, ⟨347, true, (75797/200000)⟩, ⟨269, true, (9063/25000)⟩, ⟨128, true, (252099/500000)⟩, ⟨258, true, (5793/15625)⟩, ⟨249, true, (3123/6250)⟩, ⟨239, true, (15023/40000)⟩, ⟨89, true, (97213/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨349, true, (88167/200000)⟩, ⟨347, true, (75797/200000)⟩, ⟨269, true, (9063/25000)⟩, ⟨128, true, (252099/500000)⟩, ⟨258, true, (5793/15625)⟩, ⟨249, true, (3123/6250)⟩, ⟨239, true, (15023/40000)⟩, ⟨89, true, (97213/200000)⟩, ⟨15, true, (153907/500000)⟩, ⟨14, true, (72987/200000)⟩, ⟨39, true, (104989/200000)⟩, ⟨37, true, (67789/200000)⟩, ⟨137, true, (38397/250000)⟩, ⟨27, true, (153817/1000000)⟩, ⟨478, true, (41321/250000)⟩, ⟨136, true, (130469/1000000)⟩, ⟨578, true, (176901/1000000)⟩, ⟨457, true, (121161/1000000)⟩, ⟨278, false, (73039/125000)⟩, ⟨267, false, (63711/200000)⟩, ⟨78, false, (105961/250000)⟩, ⟨17, true, (60907/500000)⟩, ⟨67, true, (17491/100000)⟩, ⟨678, true, (15289/125000)⟩, ⟨278, true, (413027/1000000)⟩, ⟨247, true, (67343/250000)⟩, ⟨579, true, (977/8000)⟩, ⟨146, true, (415781/1000000)⟩, ⟨689, true, (45531/200000)⟩, ⟨469, true, (50967/200000)⟩, ⟨269, false, (100911/200000)⟩, ⟨13, true, (303069/1000000)⟩, ⟨129, true, (72439/500000)⟩, ⟨248, true, (57081/200000)⟩, ⟨28, true, (357747/1000000)⟩, ⟨168, true, (4819/31250)⟩, ⟨347, false, (601767/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 36, 37, 38, 40, 46, 51, 53, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [15, 70, 35], ⟨138, true, (377677/1000000)⟩⟩, ⟨.polynomial 67, [72, 71, 24], ⟨378, true, (38539/125000)⟩⟩, ⟨.polynomial 1, [72, 71, 30], ⟨389, true, (82731/200000)⟩⟩, ⟨.polynomial 68, [68, 17, 65], ⟨148, true, (87821/250000)⟩⟩, ⟨.polynomial 69, [68, 20, 66], ⟨158, true, (362901/1000000)⟩⟩, ⟨.polynomial 3, [95, 38, 39, 85, 54], ⟨24, true, (278087/1000000)⟩⟩, ⟨.polynomial 4, [96, 82, 40, 38, 55], ⟨29, true, (141649/1000000)⟩⟩, ⟨.polynomial 71, [82, 78, 81, 19, 43], ⟨136, true, (13099/100000)⟩⟩]
def state23 : List Endpoint := [⟨136, true, (13099/100000)⟩, ⟨29, true, (141649/1000000)⟩, ⟨24, true, (278087/1000000)⟩, ⟨158, true, (362901/1000000)⟩, ⟨148, true, (87821/250000)⟩, ⟨389, true, (82731/200000)⟩, ⟨378, true, (38539/125000)⟩, ⟨138, true, (377677/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 73, [75, 71, 74, 3, 47], ⟨589, true, (69279/500000)⟩⟩, ⟨.polynomial 74, [88, 44, 87, 36, 47], ⟨468, true, (21821/200000)⟩⟩, ⟨.polynomial 90, [23, 70, 32, 87, 29], ⟨79, true, (95969/1000000)⟩⟩, ⟨.polynomial 91, [22, 73, 32, 9, 31], ⟨137, true, (162981/1000000)⟩⟩, ⟨.polynomial 12, [98, 90, 96, 16, 71], ⟨568, true, (17717/125000)⟩⟩, ⟨.polynomial 13, [97, 89, 20, 91, 72], ⟨689, true, (228179/1000000)⟩⟩, ⟨.polynomial 92, [19, 74, 91, 43, 44], ⟨479, true, (2173/15625)⟩⟩, ⟨.polynomial 76, [92, 1, 91, 75, 45], ⟨789, true, (21247/125000)⟩⟩]
def state24 : List Endpoint := [⟨789, true, (21247/125000)⟩, ⟨479, true, (2173/15625)⟩, ⟨689, true, (228179/1000000)⟩, ⟨568, true, (17717/125000)⟩, ⟨137, true, (162981/1000000)⟩, ⟨79, true, (95969/1000000)⟩, ⟨468, true, (21821/200000)⟩, ⟨589, true, (69279/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 93, [91, 50, 25, 98, 47, 49, 65], ⟨34, true, (112201/250000)⟩⟩, ⟨.polynomial 94, [88, 51, 39, 99, 28, 95, 35], ⟨36, true, (5549/40000)⟩⟩, ⟨.polynomial 23, [106, 6, 35, 49, 105, 93, 64], ⟨47, true, (156583/1000000)⟩⟩, ⟨.polynomial 78, [100, 11, 56, 59, 98, 91, 66], ⟨256, true, (5489/40000)⟩⟩, ⟨.polynomial 24, [98, 30, 104, 26, 54, 89, 64], ⟨26, true, (2259/12500)⟩⟩, ⟨.polynomial 79, [86, 18, 83, 21, 17, 89, 66], ⟨478, true, (174737/1000000)⟩⟩, ⟨.polynomial 80, [56, 48, 98, 109, 15, 38, 75], ⟨257, true, (166007/1000000)⟩⟩, ⟨.polynomial 27, [57, 84, 99, 44, 16, 85, 76], ⟨127, true, (81567/500000)⟩⟩]
def state25 : List Endpoint := [⟨127, true, (81567/500000)⟩, ⟨257, true, (166007/1000000)⟩, ⟨478, true, (174737/1000000)⟩, ⟨26, true, (2259/12500)⟩, ⟨256, true, (5489/40000)⟩, ⟨47, true, (156583/1000000)⟩, ⟨36, true, (5549/40000)⟩, ⟨34, true, (112201/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 95, [92, 27, 101, 23, 30, 86, 66], ⟨237, true, (12099/62500)⟩⟩, ⟨.polynomial 83, [100, 109, 34, 95, 56, 15, 83], ⟨168, true, (82359/500000)⟩⟩, ⟨.polynomial 96, [116, 10, 111, 50, 19, 88, 46], ⟨129, true, (159003/1000000)⟩⟩, ⟨.polynomial 97, [10, 89, 36, 25, 58, 5, 74], ⟨78, true, (48059/200000)⟩⟩, ⟨.polynomial 31, [106, 17, 112, 105, 62, 88, 69], ⟨789, true, (86187/500000)⟩⟩, ⟨.polynomial 34, [8, 113, 107], ⟨28, true, (1146/3125)⟩⟩, ⟨.polynomial 34, [9, 89, 114], ⟨268, false, (41449/200000)⟩⟩, ⟨.polynomial 84, [13, 115, 101], ⟨38, true, (12989/40000)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (12989/40000)⟩, ⟨268, false, (41449/200000)⟩, ⟨28, true, (1146/3125)⟩, ⟨789, true, (86187/500000)⟩, ⟨78, true, (48059/200000)⟩, ⟨129, true, (159003/1000000)⟩, ⟨168, true, (82359/500000)⟩, ⟨237, true, (12099/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨38, true, (12989/40000)⟩, ⟨268, false, (41449/200000)⟩, ⟨28, true, (1146/3125)⟩, ⟨789, true, (86187/500000)⟩, ⟨78, true, (48059/200000)⟩, ⟨129, true, (159003/1000000)⟩, ⟨168, true, (82359/500000)⟩, ⟨237, true, (12099/62500)⟩, ⟨127, true, (81567/500000)⟩, ⟨257, true, (166007/1000000)⟩, ⟨478, true, (174737/1000000)⟩, ⟨26, true, (2259/12500)⟩, ⟨256, true, (5489/40000)⟩, ⟨47, true, (156583/1000000)⟩, ⟨36, true, (5549/40000)⟩, ⟨479, true, (2173/15625)⟩, ⟨568, true, (17717/125000)⟩, ⟨137, true, (162981/1000000)⟩, ⟨79, true, (95969/1000000)⟩, ⟨468, true, (21821/200000)⟩, ⟨589, true, (69279/500000)⟩, ⟨29, true, (141649/1000000)⟩, ⟨24, true, (278087/1000000)⟩, ⟨347, true, (75797/200000)⟩, ⟨269, true, (9063/25000)⟩, ⟨15, true, (153907/500000)⟩, ⟨37, true, (67789/200000)⟩, ⟨278, false, (73039/125000)⟩, ⟨17, true, (60907/500000)⟩, ⟨278, true, (413027/1000000)⟩, ⟨247, true, (67343/250000)⟩, ⟨579, true, (977/8000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 25, 26, 33, 34, 40, 43, 50, 53, 56, 57, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 98, [26, 18, 64], ⟨39, true, (263957/500000)⟩⟩, ⟨.polynomial 35, [14, 29, 62], ⟨14, true, (371397/1000000)⟩⟩, ⟨.polynomial 36, [15, 20, 17], ⟨49, true, (48953/125000)⟩⟩, ⟨.polynomial 99, [86, 21, 34], ⟨59, true, (155547/500000)⟩⟩, ⟨.polynomial 38, [8, 22, 7], ⟨89, true, (254319/500000)⟩⟩, ⟨.polynomial 39, [12, 78, 69], ⟨239, true, (5931/15625)⟩⟩, ⟨.polynomial 85, [81, 80, 25], ⟨248, true, (59021/200000)⟩⟩, ⟨.polynomial 40, [37, 80, 22], ⟨249, true, (125361/250000)⟩⟩]
def state27 : List Endpoint := [⟨249, true, (125361/250000)⟩, ⟨248, true, (59021/200000)⟩, ⟨239, true, (5931/15625)⟩, ⟨89, true, (254319/500000)⟩, ⟨59, true, (155547/500000)⟩, ⟨49, true, (48953/125000)⟩, ⟨14, true, (371397/1000000)⟩, ⟨39, true, (263957/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 41, [20, 82, 24], ⟨258, true, (371961/1000000)⟩⟩, ⟨.polynomial 100, [18, 82, 40], ⟨259, true, (95283/250000)⟩⟩, ⟨.polynomial 47, [71, 20, 68], ⟨148, true, (360737/1000000)⟩⟩, ⟨.polynomial 48, [69, 68, 14], ⟨189, true, (179187/500000)⟩⟩, ⟨.polynomial 50, [14, 39], ⟨27, true, (78629/500000)⟩⟩, ⟨.polynomial 51, [2, 51], ⟨489, true, (73859/500000)⟩⟩, ⟨.polynomial 52, [2, 53], ⟨149, true, (131093/1000000)⟩⟩, ⟨.polynomial 54, [40], ⟨13, true, (153907/500000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (153907/500000)⟩, ⟨149, true, (131093/1000000)⟩, ⟨489, true, (73859/500000)⟩, ⟨27, true, (78629/500000)⟩, ⟨189, true, (179187/500000)⟩, ⟨148, true, (360737/1000000)⟩, ⟨259, true, (95283/250000)⟩, ⟨258, true, (371961/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [71, 90, 96, 27, 37, 60], ⟨269, false, (125369/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [72, 91, 97, 28, 14, 9, 3], ⟨469, true, (263277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [73, 92, 98, 29, 100, 9], ⟨568, true, (14197/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [74, 93, 99, 30, 23, 48], ⟨678, true, (126327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [75, 94, 100, 31, 15, 92], ⟨689, true, (232543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [74, 87, 101, 35, 19, 92, 10], ⟨146, true, (211997/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [75, 88, 102, 36, 35, 45, 32], ⟨467, true, (20247/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [75, 84, 51, 36, 19, 85, 82], ⟨579, true, (61509/500000)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (61509/500000)⟩, ⟨467, true, (20247/100000)⟩, ⟨146, true, (211997/500000)⟩, ⟨689, true, (232543/1000000)⟩, ⟨678, true, (126327/1000000)⟩, ⟨568, true, (14197/100000)⟩, ⟨469, true, (263277/1000000)⟩, ⟨269, false, (125369/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 84, 52, 107, 46, 101, 100], ⟨247, true, (273481/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [75, 1, 43, 108, 36, 37, 49], ⟨267, true, (182687/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [76, 2, 44, 109, 28, 17, 98], ⟨278, true, (420197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [75, 97, 102, 106, 14, 53, 40], ⟨67, true, (184243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 89, 36, 3, 18, 90, 87], ⟨579, true, (15481/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [75, 44, 102, 4, 115, 27, 110], ⟨17, true, (123023/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [13, 86, 103, 4, 32, 110, 79], ⟨78, false, (104963/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,6, true⟩, [14, 87, 104, 5, 14], ⟨267, false, (78869/250000)⟩⟩]
def state30 : List Endpoint := [⟨267, false, (78869/250000)⟩, ⟨78, false, (104963/250000)⟩, ⟨17, true, (123023/1000000)⟩, ⟨579, true, (15481/125000)⟩, ⟨67, true, (184243/1000000)⟩, ⟨278, true, (420197/1000000)⟩, ⟨267, true, (182687/1000000)⟩, ⟨247, true, (273481/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [15, 88, 105, 6, 33, 76], ⟨278, false, (29047/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [16, 89, 106, 7, 110, 66, 95], ⟨457, true, (60667/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [17, 90, 107, 8, 26, 16], ⟨479, true, (141819/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [18, 91, 108, 9, 26, 16, 55], ⟨578, true, (7299/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,3, false⟩, [80, 39, 109, 9, 114, 30], ⟨237, true, (194987/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [69, 14, 104, 107, 73, 113, 45], ⟨126, true, (132067/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [70, 15, 105, 108, 109, 55], ⟨136, true, (66221/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [78, 97, 49, 100, 61, 125, 41], ⟨27, true, (158767/1000000)⟩⟩]
def state31 : List Endpoint := [⟨27, true, (158767/1000000)⟩, ⟨136, true, (66221/500000)⟩, ⟨126, true, (132067/500000)⟩, ⟨237, true, (194987/1000000)⟩, ⟨578, true, (7299/40000)⟩, ⟨479, true, (141819/1000000)⟩, ⟨457, true, (60667/500000)⟩, ⟨278, false, (29047/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨27, true, (158767/1000000)⟩, ⟨136, true, (66221/500000)⟩, ⟨126, true, (132067/500000)⟩, ⟨237, true, (194987/1000000)⟩, ⟨578, true, (7299/40000)⟩, ⟨479, true, (141819/1000000)⟩, ⟨457, true, (60667/500000)⟩, ⟨278, false, (29047/50000)⟩, ⟨267, false, (78869/250000)⟩, ⟨78, false, (104963/250000)⟩, ⟨17, true, (123023/1000000)⟩, ⟨579, true, (15481/125000)⟩, ⟨67, true, (184243/1000000)⟩, ⟨278, true, (420197/1000000)⟩, ⟨267, true, (182687/1000000)⟩, ⟨247, true, (273481/1000000)⟩, ⟨467, true, (20247/100000)⟩, ⟨146, true, (211997/500000)⟩, ⟨689, true, (232543/1000000)⟩, ⟨678, true, (126327/1000000)⟩, ⟨568, true, (14197/100000)⟩, ⟨469, true, (263277/1000000)⟩, ⟨269, false, (125369/250000)⟩, ⟨13, true, (153907/500000)⟩, ⟨149, true, (131093/1000000)⟩, ⟨148, true, (360737/1000000)⟩, ⟨248, true, (59021/200000)⟩, ⟨39, true, (263957/500000)⟩, ⟨38, true, (12989/40000)⟩, ⟨28, true, (1146/3125)⟩, ⟨789, true, (86187/500000)⟩, ⟨129, true, (159003/1000000)⟩, ⟨168, true, (82359/500000)⟩, ⟨257, true, (166007/1000000)⟩, ⟨256, true, (5489/40000)⟩, ⟨47, true, (156583/1000000)⟩, ⟨79, true, (95969/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 33, 39, 40, 42, 43, 45, 46, 49, 52, 53, 58, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [42, 30, 61, 62, 23, 28, 27], ⟨37, true, (344301/1000000)⟩⟩, ⟨.polynomial 57, [0, 37, 69], ⟨39, true, (53327/100000)⟩⟩, ⟨.polynomial 58, [37, 12, 67], ⟨14, true, (186303/500000)⟩⟩, ⟨.polynomial 59, [89, 13, 67], ⟨15, true, (309023/1000000)⟩⟩, ⟨.polynomial 61, [16, 40, 64], ⟨69, true, (93303/250000)⟩⟩, ⟨.polynomial 62, [8, 81, 73], ⟨239, true, (380987/1000000)⟩⟩, ⟨.polynomial 87, [21, 82, 11], ⟨249, true, (5083/10000)⟩⟩, ⟨.polynomial 63, [41, 84, 27], ⟨258, true, (74439/200000)⟩⟩]
def state32 : List Endpoint := [⟨258, true, (74439/200000)⟩, ⟨249, true, (5083/10000)⟩, ⟨239, true, (380987/1000000)⟩, ⟨69, true, (93303/250000)⟩, ⟨15, true, (309023/1000000)⟩, ⟨14, true, (186303/500000)⟩, ⟨39, true, (53327/100000)⟩, ⟨37, true, (344301/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 101, [41, 84, 19], ⟨259, true, (76571/200000)⟩⟩, ⟨.polynomial 88, [11, 86, 41], ⟨128, true, (130463/250000)⟩⟩, ⟨.polynomial 89, [24, 86, 70], ⟨269, true, (368687/1000000)⟩⟩, ⟨.polynomial 102, [88, 0, 29], ⟨289, true, (69423/100000)⟩⟩, ⟨.polynomial 64, [86, 83, 28], ⟨347, true, (38847/100000)⟩⟩, ⟨.polynomial 65, [87, 82, 34], ⟨349, true, (449277/1000000)⟩⟩, ⟨.polynomial 66, [15, 84, 46], ⟨138, true, (4877/12500)⟩⟩, ⟨.polynomial 67, [86, 85, 34], ⟨378, true, (312327/1000000)⟩⟩]
def state33 : List Endpoint := [⟨378, true, (312327/1000000)⟩, ⟨138, true, (4877/12500)⟩, ⟨349, true, (449277/1000000)⟩, ⟨347, true, (38847/100000)⟩, ⟨289, true, (69423/100000)⟩, ⟨269, true, (368687/1000000)⟩, ⟨128, true, (130463/250000)⟩, ⟨259, true, (76571/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 1, [86, 85, 34], ⟨389, true, (418543/1000000)⟩⟩, ⟨.polynomial 3, [106, 43, 46, 96, 66], ⟨24, true, (5707/20000)⟩⟩, ⟨.polynomial 4, [107, 6, 47, 49, 67], ⟨29, true, (149563/1000000)⟩⟩, ⟨.polynomial 72, [86, 43, 85, 44, 58], ⟨489, true, (149477/1000000)⟩⟩, ⟨.polynomial 103, [43, 45, 17, 5, 67], ⟨18, true, (297357/1000000)⟩⟩, ⟨.polynomial 11, [104, 10, 16, 98, 62], ⟨689, true, (116957/500000)⟩⟩, ⟨.polynomial 74, [100, 54, 99, 39, 60], ⟨468, true, (112689/1000000)⟩⟩, ⟨.polynomial 90, [23, 83, 35, 99, 31], ⟨79, true, (25279/250000)⟩⟩]
def state34 : List Endpoint := [⟨79, true, (25279/250000)⟩, ⟨468, true, (112689/1000000)⟩, ⟨689, true, (116957/500000)⟩, ⟨18, true, (297357/1000000)⟩, ⟨489, true, (149477/1000000)⟩, ⟨29, true, (149563/1000000)⟩, ⟨24, true, (5707/20000)⟩, ⟨389, true, (418543/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 91, [23, 86, 34, 8, 33], ⟨137, true, (167781/1000000)⟩⟩, ⟨.polynomial 12, [110, 102, 108, 17, 84], ⟨568, true, (28403/200000)⟩⟩, ⟨.polynomial 15, [17, 6, 14, 92, 76], ⟨589, true, (14123/100000)⟩⟩, ⟨.polynomial 92, [20, 87, 103, 48, 49], ⟨479, true, (14309/100000)⟩⟩, ⟨.polynomial 104, [53, 116, 13, 115, 101, 24, 75], ⟨58, true, (183507/500000)⟩⟩, ⟨.polynomial 93, [104, 58, 26, 110, 52, 55, 78], ⟨34, true, (92507/200000)⟩⟩, ⟨.polynomial 94, [101, 59, 42, 111, 29, 107, 37], ⟨36, true, (71659/500000)⟩⟩, ⟨.polynomial 23, [118, 6, 37, 54, 117, 106, 77], ⟨47, true, (79223/500000)⟩⟩]
def state35 : List Endpoint := [⟨47, true, (79223/500000)⟩, ⟨36, true, (71659/500000)⟩, ⟨34, true, (92507/200000)⟩, ⟨58, true, (183507/500000)⟩, ⟨479, true, (14309/100000)⟩, ⟨589, true, (14123/100000)⟩, ⟨568, true, (28403/200000)⟩, ⟨137, true, (167781/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 78, [112, 33, 69, 72, 110, 104, 79], ⟨256, true, (4299/31250)⟩⟩, ⟨.polynomial 24, [110, 31, 116, 27, 62, 102, 77], ⟨26, true, (183981/1000000)⟩⟩, ⟨.polynomial 79, [99, 17, 96, 20, 59, 102, 79], ⟨478, true, (89019/500000)⟩⟩, ⟨.polynomial 105, [124, 12, 14, 113, 64, 52, 84], ⟨46, true, (235679/1000000)⟩⟩, ⟨.polynomial 80, [65, 47, 24, 122, 17, 40, 89], ⟨257, true, (21371/125000)⟩⟩, ⟨.polynomial 27, [66, 98, 25, 47, 18, 99, 90], ⟨127, true, (16617/100000)⟩⟩, ⟨.polynomial 95, [106, 28, 114, 23, 32, 100, 80], ⟨237, true, (199057/1000000)⟩⟩, ⟨.polynomial 83, [114, 122, 36, 109, 62, 16, 97], ⟨168, true, (167641/1000000)⟩⟩]
def state36 : List Endpoint := [⟨168, true, (167641/1000000)⟩, ⟨237, true, (199057/1000000)⟩, ⟨127, true, (16617/100000)⟩, ⟨257, true, (21371/125000)⟩, ⟨46, true, (235679/1000000)⟩, ⟨478, true, (89019/500000)⟩, ⟨26, true, (183981/1000000)⟩, ⟨256, true, (4299/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨168, true, (167641/1000000)⟩, ⟨237, true, (199057/1000000)⟩, ⟨127, true, (16617/100000)⟩, ⟨257, true, (21371/125000)⟩, ⟨46, true, (235679/1000000)⟩, ⟨478, true, (89019/500000)⟩, ⟨26, true, (183981/1000000)⟩, ⟨256, true, (4299/31250)⟩, ⟨47, true, (79223/500000)⟩, ⟨36, true, (71659/500000)⟩, ⟨34, true, (92507/200000)⟩, ⟨58, true, (183507/500000)⟩, ⟨479, true, (14309/100000)⟩, ⟨589, true, (14123/100000)⟩, ⟨568, true, (28403/200000)⟩, ⟨137, true, (167781/1000000)⟩, ⟨79, true, (25279/250000)⟩, ⟨468, true, (112689/1000000)⟩, ⟨689, true, (116957/500000)⟩, ⟨489, true, (149477/1000000)⟩, ⟨29, true, (149563/1000000)⟩, ⟨24, true, (5707/20000)⟩, ⟨378, true, (312327/1000000)⟩, ⟨347, true, (38847/100000)⟩, ⟨269, true, (368687/1000000)⟩, ⟨15, true, (309023/1000000)⟩, ⟨14, true, (186303/500000)⟩, ⟨37, true, (344301/1000000)⟩, ⟨278, false, (29047/50000)⟩, ⟨78, false, (104963/250000)⟩, ⟨17, true, (123023/1000000)⟩, ⟨579, true, (15481/125000)⟩, ⟨278, true, (420197/1000000)⟩, ⟨247, true, (273481/1000000)⟩, ⟨13, true, (153907/500000)⟩, ⟨28, true, (1146/3125)⟩, ⟨789, true, (86187/500000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 27, 29, 36, 37, 39, 47, 49, 50, 51, 53, 55, 63, 69, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 96, [88, 36, 84, 32, 20, 62, 29], ⟨129, true, (164387/1000000)⟩⟩, ⟨.polynomial 97, [11, 63, 27, 23, 35, 6, 48], ⟨78, true, (248393/1000000)⟩⟩, ⟨.polynomial 31, [79, 18, 85, 78, 37, 62, 43], ⟨789, true, (88413/500000)⟩⟩, ⟨.polynomial 34, [9, 86, 80], ⟨28, true, (369981/1000000)⟩⟩, ⟨.polynomial 34, [10, 63, 87], ⟨268, false, (12749/62500)⟩⟩, ⟨.polynomial 106, [14, 9, 79], ⟨34, true, (471997/1000000)⟩⟩, ⟨.polynomial 84, [15, 89, 76], ⟨38, true, (164659/500000)⟩⟩, ⟨.polynomial 98, [34, 23, 75], ⟨39, true, (538417/1000000)⟩⟩]
def state37 : List Endpoint := [⟨39, true, (538417/1000000)⟩, ⟨38, true, (164659/500000)⟩, ⟨34, true, (471997/1000000)⟩, ⟨268, false, (12749/62500)⟩, ⟨28, true, (369981/1000000)⟩, ⟨789, true, (88413/500000)⟩, ⟨78, true, (248393/1000000)⟩, ⟨129, true, (164387/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 35, [16, 38, 73], ⟨14, true, (374469/1000000)⟩⟩, ⟨.polynomial 36, [17, 25, 21], ⟨49, true, (100663/250000)⟩⟩, ⟨.polynomial 99, [95, 26, 41], ⟨59, true, (79491/250000)⟩⟩, ⟨.polynomial 38, [9, 27, 8], ⟨89, true, (105267/200000)⟩⟩, ⟨.polynomial 39, [13, 88, 80], ⟨239, true, (385057/1000000)⟩⟩, ⟨.polynomial 85, [91, 90, 30], ⟨248, true, (298689/1000000)⟩⟩, ⟨.polynomial 40, [47, 90, 26], ⟨249, true, (509571/1000000)⟩⟩, ⟨.polynomial 41, [22, 92, 29], ⟨258, true, (372583/1000000)⟩⟩]
def state38 : List Endpoint := [⟨258, true, (372583/1000000)⟩, ⟨249, true, (509571/1000000)⟩, ⟨248, true, (298689/1000000)⟩, ⟨239, true, (385057/1000000)⟩, ⟨89, true, (105267/200000)⟩, ⟨59, true, (79491/250000)⟩, ⟨49, true, (100663/250000)⟩, ⟨14, true, (374469/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 100, [19, 92, 47], ⟨259, true, (48477/125000)⟩⟩, ⟨.polynomial 43, [94, 41, 35], ⟨289, true, (695601/1000000)⟩⟩, ⟨.polynomial 45, [65, 33, 83], ⟨347, false, (300767/500000)⟩⟩, ⟨.polynomial 47, [84, 24, 81], ⟨148, true, (182019/500000)⟩⟩, ⟨.polynomial 48, [82, 81, 17], ⟨189, true, (181413/500000)⟩⟩, ⟨.polynomial 50, [17, 49], ⟨27, true, (39969/250000)⟩⟩, ⟨.polynomial 52, [1, 65], ⟨149, true, (66361/500000)⟩⟩, ⟨.polynomial 54, [48], ⟨13, true, (309023/1000000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (309023/1000000)⟩, ⟨149, true, (66361/500000)⟩, ⟨27, true, (39969/250000)⟩, ⟨189, true, (181413/500000)⟩, ⟨148, true, (182019/500000)⟩, ⟨347, false, (300767/500000)⟩, ⟨289, true, (695601/1000000)⟩, ⟨259, true, (48477/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [83, 101, 107, 30, 44, 72], ⟨269, false, (249973/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [84, 102, 108, 31, 15, 10, 44], ⟨469, true, (268059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [85, 103, 109, 32, 37, 10], ⟨568, true, (143009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [86, 104, 110, 33, 25, 59], ⟨678, true, (129279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [87, 105, 111, 34, 16, 10], ⟨689, true, (9451/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [86, 99, 112, 38, 20, 104, 9], ⟨146, true, (213323/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [87, 100, 113, 39, 38, 53, 35], ⟨467, true, (206307/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [87, 96, 61, 39, 20, 97, 94], ⟨579, true, (30991/250000)⟩⟩]
def state40 : List Endpoint := [⟨579, true, (30991/250000)⟩, ⟨467, true, (206307/1000000)⟩, ⟨146, true, (213323/500000)⟩, ⟨689, true, (9451/40000)⟩, ⟨678, true, (129279/1000000)⟩, ⟨568, true, (143009/1000000)⟩, ⟨469, true, (268059/1000000)⟩, ⟨269, false, (249973/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [87, 96, 62, 117, 53, 112, 111], ⟨247, true, (274649/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [87, 1, 49, 118, 39, 40, 57], ⟨267, true, (184663/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [88, 2, 50, 119, 30, 18, 16], ⟨278, true, (52847/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [87, 109, 113, 117, 13, 62, 43], ⟨67, true, (46687/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [87, 101, 38, 3, 19, 102, 99], ⟨579, true, (31141/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [87, 49, 113, 4, 125, 28, 121], ⟨17, true, (61677/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [13, 98, 114, 4, 34, 121, 91], ⟨78, false, (418073/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,6, true⟩, [14, 99, 115, 5, 14], ⟨267, false, (156973/500000)⟩⟩]
def state41 : List Endpoint := [⟨267, false, (156973/500000)⟩, ⟨78, false, (418073/1000000)⟩, ⟨17, true, (61677/500000)⟩, ⟨579, true, (31141/250000)⟩, ⟨67, true, (46687/250000)⟩, ⟨278, true, (52847/125000)⟩, ⟨267, true, (184663/1000000)⟩, ⟨247, true, (274649/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨267, false, (156973/500000)⟩, ⟨78, false, (418073/1000000)⟩, ⟨17, true, (61677/500000)⟩, ⟨579, true, (31141/250000)⟩, ⟨67, true, (46687/250000)⟩, ⟨278, true, (52847/125000)⟩, ⟨267, true, (184663/1000000)⟩, ⟨247, true, (274649/1000000)⟩, ⟨467, true, (206307/1000000)⟩, ⟨146, true, (213323/500000)⟩, ⟨689, true, (9451/40000)⟩, ⟨678, true, (129279/1000000)⟩, ⟨568, true, (143009/1000000)⟩, ⟨469, true, (268059/1000000)⟩, ⟨269, false, (249973/500000)⟩, ⟨13, true, (309023/1000000)⟩, ⟨149, true, (66361/500000)⟩, ⟨148, true, (182019/500000)⟩, ⟨347, false, (300767/500000)⟩, ⟨258, true, (372583/1000000)⟩, ⟨249, true, (509571/1000000)⟩, ⟨248, true, (298689/1000000)⟩, ⟨239, true, (385057/1000000)⟩, ⟨89, true, (105267/200000)⟩, ⟨39, true, (538417/1000000)⟩, ⟨38, true, (164659/500000)⟩, ⟨34, true, (471997/1000000)⟩, ⟨268, false, (12749/62500)⟩, ⟨28, true, (369981/1000000)⟩, ⟨789, true, (88413/500000)⟩, ⟨129, true, (164387/1000000)⟩, ⟨168, true, (167641/1000000)⟩, ⟨127, true, (16617/100000)⟩, ⟨257, true, (21371/125000)⟩, ⟨478, true, (89019/500000)⟩, ⟨256, true, (4299/31250)⟩, ⟨47, true, (79223/500000)⟩, ⟨58, true, (183507/500000)⟩, ⟨589, true, (14123/100000)⟩, ⟨137, true, (167781/1000000)⟩, ⟨79, true, (25279/250000)⟩, ⟨24, true, (5707/20000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 45, 47, 48, 51, 53, 55, 56, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [14, 64, 80, 6, 27, 53], ⟨278, false, (36217/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [15, 65, 81, 7, 85, 43, 71], ⟨457, true, (121421/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [16, 66, 82, 8, 22, 15], ⟨479, true, (72327/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [17, 67, 83, 9, 22, 15, 41], ⟨578, true, (184597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [22, 12, 79, 82, 49, 87, 36], ⟨126, true, (266437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [23, 13, 80, 83, 84, 44], ⟨136, true, (26647/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [54, 72, 40, 75, 47, 98, 34], ⟨27, true, (40069/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [54, 36, 72, 73, 22, 32, 31], ⟨37, true, (173731/500000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (173731/500000)⟩, ⟨27, true, (40069/250000)⟩, ⟨136, true, (26647/200000)⟩, ⟨126, true, (266437/1000000)⟩, ⟨578, true, (184597/1000000)⟩, ⟨479, true, (72327/500000)⟩, ⟨457, true, (121421/1000000)⟩, ⟨278, false, (36217/62500)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 57, [0, 48, 80], ⟨39, true, (270789/500000)⟩⟩, ⟨.polynomial 58, [45, 11, 78], ⟨14, true, (937/2500)⟩⟩, ⟨.polynomial 59, [99, 12, 78], ⟨15, true, (154677/500000)⟩⟩, ⟨.polynomial 87, [18, 91, 8], ⟨249, true, (512303/1000000)⟩⟩, ⟨.polynomial 63, [47, 93, 24], ⟨258, true, (373577/1000000)⟩⟩, ⟨.polynomial 101, [46, 93, 16], ⟨259, true, (97133/250000)⟩⟩, ⟨.polynomial 88, [9, 95, 45], ⟨128, true, (263539/500000)⟩⟩, ⟨.polynomial 89, [21, 95, 79], ⟨269, true, (370663/1000000)⟩⟩]
def state43 : List Endpoint := [⟨269, true, (370663/1000000)⟩, ⟨128, true, (263539/500000)⟩, ⟨259, true, (97133/250000)⟩, ⟨258, true, (373577/1000000)⟩, ⟨249, true, (512303/1000000)⟩, ⟨15, true, (154677/500000)⟩, ⟨14, true, (937/2500)⟩, ⟨39, true, (270789/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 102, [97, 0, 26], ⟨289, true, (349969/500000)⟩⟩, ⟨.polynomial 64, [95, 92, 25], ⟨347, true, (392307/1000000)⟩⟩, ⟨.polynomial 65, [96, 91, 31], ⟨349, true, (454059/1000000)⟩⟩, ⟨.polynomial 66, [13, 93, 50], ⟨138, true, (98469/250000)⟩⟩, ⟨.polynomial 67, [95, 94, 31], ⟨378, true, (315279/1000000)⟩⟩, ⟨.polynomial 1, [95, 94, 31], ⟨389, true, (16891/40000)⟩⟩, ⟨.polynomial 3, [114, 43, 50, 105, 76], ⟨24, true, (71999/250000)⟩⟩, ⟨.polynomial 4, [115, 6, 51, 53, 77], ⟨29, true, (30653/200000)⟩⟩]
def state44 : List Endpoint := [⟨29, true, (30653/200000)⟩, ⟨24, true, (71999/250000)⟩, ⟨389, true, (16891/40000)⟩, ⟨378, true, (315279/1000000)⟩, ⟨138, true, (98469/250000)⟩, ⟨349, true, (454059/1000000)⟩, ⟨347, true, (392307/1000000)⟩, ⟨289, true, (349969/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 72, [95, 40, 94, 41, 68], ⟨489, true, (2359/15625)⟩⟩, ⟨.polynomial 103, [40, 42, 15, 5, 77], ⟨18, true, (150827/500000)⟩⟩, ⟨.polynomial 74, [108, 57, 107, 35, 69], ⟨468, true, (28439/250000)⟩⟩, ⟨.polynomial 90, [20, 91, 31, 107, 27], ⟨79, true, (51399/500000)⟩⟩, ⟨.polynomial 91, [20, 94, 30, 7, 29], ⟨137, true, (42579/250000)⟩⟩, ⟨.polynomial 12, [66, 110, 116, 16, 92], ⟨568, true, (143201/1000000)⟩⟩, ⟨.polynomial 13, [117, 13, 53, 111, 93], ⟨689, true, (118557/500000)⟩⟩, ⟨.polynomial 15, [17, 6, 14, 101, 86], ⟨589, true, (28701/200000)⟩⟩]
def state45 : List Endpoint := [⟨589, true, (28701/200000)⟩, ⟨689, true, (118557/500000)⟩, ⟨568, true, (143201/1000000)⟩, ⟨137, true, (42579/250000)⟩, ⟨79, true, (51399/500000)⟩, ⟨468, true, (28439/250000)⟩, ⟨18, true, (150827/500000)⟩, ⟨489, true, (2359/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨589, true, (28701/200000)⟩, ⟨689, true, (118557/500000)⟩, ⟨568, true, (143201/1000000)⟩, ⟨137, true, (42579/250000)⟩, ⟨79, true, (51399/500000)⟩, ⟨468, true, (28439/250000)⟩, ⟨18, true, (150827/500000)⟩, ⟨489, true, (2359/15625)⟩, ⟨29, true, (30653/200000)⟩, ⟨24, true, (71999/250000)⟩, ⟨389, true, (16891/40000)⟩, ⟨378, true, (315279/1000000)⟩, ⟨138, true, (98469/250000)⟩, ⟨349, true, (454059/1000000)⟩, ⟨347, true, (392307/1000000)⟩, ⟨289, true, (349969/500000)⟩, ⟨269, true, (370663/1000000)⟩, ⟨128, true, (263539/500000)⟩, ⟨249, true, (512303/1000000)⟩, ⟨15, true, (154677/500000)⟩, ⟨14, true, (937/2500)⟩, ⟨39, true, (270789/500000)⟩, ⟨37, true, (173731/500000)⟩, ⟨136, true, (26647/200000)⟩, ⟨578, true, (184597/1000000)⟩, ⟨457, true, (121421/1000000)⟩, ⟨278, false, (36217/62500)⟩, ⟨78, false, (418073/1000000)⟩, ⟨17, true, (61677/500000)⟩, ⟨579, true, (31141/250000)⟩, ⟨67, true, (46687/250000)⟩, ⟨278, true, (52847/125000)⟩, ⟨247, true, (274649/1000000)⟩, ⟨146, true, (213323/500000)⟩, ⟨469, true, (268059/1000000)⟩, ⟨269, false, (249973/500000)⟩, ⟨13, true, (309023/1000000)⟩, ⟨148, true, (182019/500000)⟩, ⟨239, true, (385057/1000000)⟩, ⟨34, true, (471997/1000000)⟩, ⟨28, true, (369981/1000000)⟩, ⟨789, true, (88413/500000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 28, 30, 31, 33, 34, 35, 36, 37, 39, 41, 45, 46, 47, 49, 54, 58, 60, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 92, [18, 64, 80, 34, 35], ⟨479, true, (145163/1000000)⟩⟩, ⟨.polynomial 104, [38, 92, 13, 91, 78, 20, 53], ⟨58, true, (370137/1000000)⟩⟩, ⟨.polynomial 94, [77, 42, 32, 87, 24, 83, 28], ⟨36, true, (72557/500000)⟩⟩, ⟨.polynomial 23, [93, 6, 28, 39, 92, 82, 54], ⟨47, true, (31849/200000)⟩⟩, ⟨.polynomial 78, [88, 27, 46, 49, 86, 80, 56], ⟨256, true, (27551/200000)⟩⟩, ⟨.polynomial 24, [86, 26, 92, 43, 45, 78, 54], ⟨26, true, (46557/250000)⟩⟩, ⟨.polynomial 79, [75, 16, 72, 19, 43, 78, 56], ⟨478, true, (719/4000)⟩⟩, ⟨.polynomial 105, [99, 12, 13, 89, 47, 40, 61], ⟨46, true, (59791/250000)⟩⟩]
def state46 : List Endpoint := [⟨46, true, (59791/250000)⟩, ⟨478, true, (719/4000)⟩, ⟨26, true, (46557/250000)⟩, ⟨256, true, (27551/200000)⟩, ⟨47, true, (31849/200000)⟩, ⟨36, true, (72557/500000)⟩, ⟨58, true, (370137/1000000)⟩, ⟨479, true, (145163/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 80, [48, 37, 23, 97, 16, 32, 66], ⟨257, true, (43427/250000)⟩⟩, ⟨.polynomial 27, [49, 74, 24, 37, 17, 75, 67], ⟨127, true, (8407/50000)⟩⟩, ⟨.polynomial 95, [82, 27, 90, 22, 48, 76, 57], ⟨237, true, (10053/50000)⟩⟩, ⟨.polynomial 83, [90, 98, 31, 85, 47, 16, 73], ⟨168, true, (1053/6250)⟩⟩, ⟨.polynomial 96, [104, 53, 100, 43, 20, 78, 39], ⟨129, true, (83737/500000)⟩⟩, ⟨.polynomial 97, [52, 79, 33, 24, 49, 6, 65], ⟨78, true, (126177/500000)⟩⟩, ⟨.polynomial 31, [95, 18, 101, 94, 54, 78, 60], ⟨789, true, (35677/200000)⟩⟩, ⟨.polynomial 34, [9, 102, 96], ⟨28, true, (93057/250000)⟩⟩]
def state47 : List Endpoint := [⟨28, true, (93057/250000)⟩, ⟨789, true, (35677/200000)⟩, ⟨78, true, (126177/500000)⟩, ⟨129, true, (83737/500000)⟩, ⟨168, true, (1053/6250)⟩, ⟨237, true, (10053/50000)⟩, ⟨127, true, (8407/50000)⟩, ⟨257, true, (43427/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 34, [10, 79, 103], ⟨268, false, (201737/1000000)⟩⟩, ⟨.polynomial 106, [14, 9, 95], ⟨34, true, (238639/500000)⟩⟩, ⟨.polynomial 84, [15, 105, 92], ⟨38, true, (165557/500000)⟩⟩, ⟨.polynomial 98, [41, 23, 91], ⟨39, true, (27163/50000)⟩⟩, ⟨.polynomial 35, [16, 48, 89], ⟨14, true, (375599/1000000)⟩⟩, ⟨.polynomial 36, [17, 25, 20], ⟨49, true, (203603/500000)⟩⟩, ⟨.polynomial 38, [8, 26, 7], ⟨89, true, (533537/1000000)⟩⟩, ⟨.polynomial 39, [12, 103, 95], ⟨239, true, (19353/50000)⟩⟩]
def state48 : List Endpoint := [⟨239, true, (19353/50000)⟩, ⟨89, true, (533537/1000000)⟩, ⟨49, true, (203603/500000)⟩, ⟨14, true, (375599/1000000)⟩, ⟨39, true, (27163/50000)⟩, ⟨38, true, (165557/500000)⟩, ⟨34, true, (238639/500000)⟩, ⟨268, false, (201737/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 85, [106, 105, 29], ⟨248, true, (74939/250000)⟩⟩, ⟨.polynomial 40, [57, 105, 24], ⟨249, true, (128203/250000)⟩⟩, ⟨.polynomial 41, [21, 107, 28], ⟨258, true, (93489/250000)⟩⟩, ⟨.polynomial 100, [18, 107, 56], ⟨259, true, (48909/125000)⟩⟩, ⟨.polynomial 43, [109, 44, 29], ⟨289, true, (700777/1000000)⟩⟩, ⟨.polynomial 45, [81, 32, 98], ⟨347, false, (598999/1000000)⟩⟩, ⟨.polynomial 47, [99, 23, 96], ⟨148, true, (1463/4000)⟩⟩, ⟨.polynomial 48, [97, 96, 16], ⟨189, true, (72877/200000)⟩⟩]
def state49 : List Endpoint := [⟨189, true, (72877/200000)⟩, ⟨148, true, (1463/4000)⟩, ⟨347, false, (598999/1000000)⟩, ⟨289, true, (700777/1000000)⟩, ⟨259, true, (48909/125000)⟩, ⟨258, true, (93489/250000)⟩, ⟨249, true, (128203/250000)⟩, ⟨248, true, (74939/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [16, 58], ⟨27, true, (161381/1000000)⟩⟩, ⟨.polynomial 52, [1, 81], ⟨149, true, (33323/250000)⟩⟩, ⟨.polynomial 54, [53], ⟨13, true, (154677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [98, 116, 122, 29, 43, 88], ⟨269, false, (49923/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [99, 117, 123, 30, 14, 10, 43], ⟨469, true, (135243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [100, 118, 124, 31, 35, 10], ⟨568, true, (71939/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [101, 119, 125, 32, 24, 69], ⟨678, true, (8159/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [102, 120, 126, 33, 16, 10], ⟨689, true, (59667/250000)⟩⟩]
def state50 : List Endpoint := [⟨689, true, (59667/250000)⟩, ⟨678, true, (8159/62500)⟩, ⟨568, true, (71939/500000)⟩, ⟨469, true, (135243/500000)⟩, ⟨269, false, (49923/100000)⟩, ⟨13, true, (154677/500000)⟩, ⟨149, true, (33323/250000)⟩, ⟨27, true, (161381/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨689, true, (59667/250000)⟩, ⟨678, true, (8159/62500)⟩, ⟨568, true, (71939/500000)⟩, ⟨469, true, (135243/500000)⟩, ⟨269, false, (49923/100000)⟩, ⟨13, true, (154677/500000)⟩, ⟨149, true, (33323/250000)⟩, ⟨27, true, (161381/1000000)⟩, ⟨148, true, (1463/4000)⟩, ⟨347, false, (598999/1000000)⟩, ⟨289, true, (700777/1000000)⟩, ⟨259, true, (48909/125000)⟩, ⟨258, true, (93489/250000)⟩, ⟨249, true, (128203/250000)⟩, ⟨248, true, (74939/250000)⟩, ⟨239, true, (19353/50000)⟩, ⟨89, true, (533537/1000000)⟩, ⟨14, true, (375599/1000000)⟩, ⟨39, true, (27163/50000)⟩, ⟨38, true, (165557/500000)⟩, ⟨34, true, (238639/500000)⟩, ⟨268, false, (201737/1000000)⟩, ⟨28, true, (93057/250000)⟩, ⟨789, true, (35677/200000)⟩, ⟨78, true, (126177/500000)⟩, ⟨129, true, (83737/500000)⟩, ⟨168, true, (1053/6250)⟩, ⟨127, true, (8407/50000)⟩, ⟨257, true, (43427/250000)⟩, ⟨478, true, (719/4000)⟩, ⟨26, true, (46557/250000)⟩, ⟨256, true, (27551/200000)⟩, ⟨47, true, (31849/200000)⟩, ⟨36, true, (72557/500000)⟩, ⟨58, true, (370137/1000000)⟩, ⟨479, true, (145163/1000000)⟩, ⟨589, true, (28701/200000)⟩, ⟨137, true, (42579/250000)⟩, ⟨79, true, (51399/500000)⟩, ⟨24, true, (71999/250000)⟩, ⟨347, true, (392307/1000000)⟩, ⟨269, true, (370663/1000000)⟩, ⟨37, true, (173731/500000)⟩, ⟨17, true, (61677/500000)⟩, ⟨579, true, (31141/250000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 49, 54, 56, 62, 68, 69, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 77, 90, 33, 17, 82, 8], ⟨146, true, (13373/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [65, 78, 91, 34, 33, 41, 30], ⟨467, true, (51999/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [65, 73, 45, 94, 41, 89, 88], ⟨247, true, (137537/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [65, 47, 41, 95, 33, 34, 44], ⟨267, true, (185629/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [66, 48, 42, 96, 26, 16, 14], ⟨278, true, (212673/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [65, 86, 90, 94, 12, 47, 37], ⟨67, true, (188011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 78, 33, 3, 17, 79, 76], ⟨579, true, (62467/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [65, 42, 90, 4, 102, 24, 98], ⟨17, true, (30869/250000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (30869/250000)⟩, ⟨579, true, (62467/500000)⟩, ⟨67, true, (188011/1000000)⟩, ⟨278, true, (212673/500000)⟩, ⟨267, true, (185629/1000000)⟩, ⟨247, true, (137537/500000)⟩, ⟨467, true, (51999/250000)⟩, ⟨146, true, (13373/31250)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [12, 75, 91, 4, 30, 98, 69], ⟨78, false, (417103/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,6, true⟩, [13, 76, 92, 5, 13], ⟨267, false, (31323/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [14, 77, 93, 6, 31, 66], ⟨278, false, (72331/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [15, 78, 94, 7, 98, 56, 84], ⟨457, true, (60731/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [16, 79, 95, 8, 25, 15], ⟨479, true, (72959/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [17, 80, 96, 9, 25, 15, 49], ⟨578, true, (23313/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [23, 12, 92, 95, 96, 51], ⟨136, true, (8387/62500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [65, 38, 83, 84, 20, 34, 33], ⟨37, true, (348713/1000000)⟩⟩]
def state52 : List Endpoint := [⟨37, true, (348713/1000000)⟩, ⟨136, true, (8387/62500)⟩, ⟨578, true, (23313/125000)⟩, ⟨479, true, (72959/500000)⟩, ⟨457, true, (60731/500000)⟩, ⟨278, false, (72331/125000)⟩, ⟨267, false, (31323/100000)⟩, ⟨78, false, (417103/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 57, [0, 54, 91], ⟨39, true, (544511/1000000)⟩⟩, ⟨.polynomial 58, [49, 9, 89], ⟨14, true, (375721/1000000)⟩⟩, ⟨.polynomial 59, [110, 10, 89], ⟨15, true, (77369/250000)⟩⟩, ⟨.polynomial 87, [16, 102, 6], ⟨249, true, (64249/125000)⟩⟩, ⟨.polynomial 63, [51, 104, 22], ⟨258, true, (374633/1000000)⟩⟩, ⟨.polynomial 101, [49, 104, 14], ⟨259, true, (195821/500000)⟩⟩, ⟨.polynomial 89, [18, 105, 89], ⟨269, true, (371629/1000000)⟩⟩, ⟨.polynomial 102, [107, 0, 23], ⟨289, true, (703297/1000000)⟩⟩]
def state53 : List Endpoint := [⟨289, true, (703297/1000000)⟩, ⟨269, true, (371629/1000000)⟩, ⟨259, true, (195821/500000)⟩, ⟨258, true, (374633/1000000)⟩, ⟨249, true, (64249/125000)⟩, ⟨15, true, (77369/250000)⟩, ⟨14, true, (375721/1000000)⟩, ⟨39, true, (544511/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 64, [105, 102, 22], ⟨347, true, (98499/250000)⟩⟩, ⟨.polynomial 65, [106, 101, 28], ⟨349, true, (228243/500000)⟩⟩, ⟨.polynomial 66, [11, 103, 52], ⟨138, true, (49459/125000)⟩⟩, ⟨.polynomial 67, [105, 104, 28], ⟨378, true, (4946/15625)⟩⟩, ⟨.polynomial 1, [105, 104, 28], ⟨389, true, (106167/250000)⟩⟩, ⟨.polynomial 3, [124, 43, 51, 115, 86], ⟨24, true, (14483/50000)⟩⟩, ⟨.polynomial 4, [125, 6, 52, 55, 87], ⟨29, true, (155493/1000000)⟩⟩, ⟨.polynomial 72, [105, 37, 104, 39, 78], ⟨489, true, (151669/1000000)⟩⟩]
def state54 : List Endpoint := [⟨489, true, (151669/1000000)⟩, ⟨29, true, (155493/1000000)⟩, ⟨24, true, (14483/50000)⟩, ⟨389, true, (106167/250000)⟩, ⟨378, true, (4946/15625)⟩, ⟨138, true, (49459/125000)⟩, ⟨349, true, (228243/500000)⟩, ⟨347, true, (98499/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨489, true, (151669/1000000)⟩, ⟨29, true, (155493/1000000)⟩, ⟨24, true, (14483/50000)⟩, ⟨389, true, (106167/250000)⟩, ⟨378, true, (4946/15625)⟩, ⟨138, true, (49459/125000)⟩, ⟨349, true, (228243/500000)⟩, ⟨347, true, (98499/250000)⟩, ⟨289, true, (703297/1000000)⟩, ⟨269, true, (371629/1000000)⟩, ⟨259, true, (195821/500000)⟩, ⟨258, true, (374633/1000000)⟩, ⟨249, true, (64249/125000)⟩, ⟨15, true, (77369/250000)⟩, ⟨14, true, (375721/1000000)⟩, ⟨39, true, (544511/1000000)⟩, ⟨37, true, (348713/1000000)⟩, ⟨136, true, (8387/62500)⟩, ⟨578, true, (23313/125000)⟩, ⟨457, true, (60731/500000)⟩, ⟨278, false, (72331/125000)⟩, ⟨267, false, (31323/100000)⟩, ⟨78, false, (417103/1000000)⟩, ⟨17, true, (30869/250000)⟩, ⟨579, true, (62467/500000)⟩, ⟨67, true, (188011/1000000)⟩, ⟨278, true, (212673/500000)⟩, ⟨247, true, (137537/500000)⟩, ⟨146, true, (13373/31250)⟩, ⟨469, true, (135243/500000)⟩, ⟨269, false, (49923/100000)⟩, ⟨13, true, (154677/500000)⟩, ⟨27, true, (161381/1000000)⟩, ⟨148, true, (1463/4000)⟩, ⟨239, true, (19353/50000)⟩, ⟨89, true, (533537/1000000)⟩, ⟨38, true, (165557/500000)⟩, ⟨34, true, (238639/500000)⟩, ⟨28, true, (93057/250000)⟩, ⟨789, true, (35677/200000)⟩, ⟨78, true, (126177/500000)⟩, ⟨168, true, (1053/6250)⟩, ⟨58, true, (370137/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 35, 36, 37, 39, 40, 47, 48, 51, 52, 54, 55, 56, 58, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 103, [31, 33, 14, 5, 53], ⟨18, true, (303611/1000000)⟩⟩, ⟨.polynomial 74, [84, 42, 83, 29, 45], ⟨468, true, (114163/1000000)⟩⟩, ⟨.polynomial 90, [34, 67, 27, 83, 23], ⟨79, true, (12967/125000)⟩⟩, ⟨.polynomial 91, [19, 70, 26, 7, 25], ⟨137, true, (85729/500000)⟩⟩, ⟨.polynomial 12, [46, 86, 92, 15, 68], ⟨568, true, (144009/1000000)⟩⟩, ⟨.polynomial 13, [93, 13, 40, 87, 69], ⟨689, true, (59789/250000)⟩⟩, ⟨.polynomial 15, [16, 6, 14, 77, 62], ⟨589, true, (72363/500000)⟩⟩, ⟨.polynomial 92, [19, 72, 88, 36, 37], ⟨479, true, (146137/1000000)⟩⟩]
def state55 : List Endpoint := [⟨479, true, (146137/1000000)⟩, ⟨589, true, (72363/500000)⟩, ⟨689, true, (59789/250000)⟩, ⟨568, true, (144009/1000000)⟩, ⟨137, true, (85729/500000)⟩, ⟨79, true, (12967/125000)⟩, ⟨468, true, (114163/1000000)⟩, ⟨18, true, (303611/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 104, [41, 100, 13, 99, 86, 21, 61], ⟨58, true, (371721/1000000)⟩⟩, ⟨.polynomial 107, [82, 47, 90, 45, 43, 49, 68], ⟨237, true, (203119/1000000)⟩⟩, ⟨.polynomial 94, [86, 48, 35, 96, 26, 92, 30], ⟨36, true, (73043/500000)⟩⟩, ⟨.polynomial 23, [102, 7, 30, 42, 101, 91, 63], ⟨47, true, (6383/40000)⟩⟩, ⟨.polynomial 78, [97, 29, 55, 58, 95, 89, 65], ⟨256, true, (6899/50000)⟩⟩, ⟨.polynomial 24, [95, 28, 101, 47, 51, 87, 63], ⟨26, true, (187259/1000000)⟩⟩, ⟨.polynomial 79, [84, 17, 81, 20, 47, 87, 65], ⟨478, true, (180697/1000000)⟩⟩, ⟨.polynomial 105, [108, 13, 14, 98, 53, 43, 70], ⟨46, true, (241183/1000000)⟩⟩]
def state56 : List Endpoint := [⟨46, true, (241183/1000000)⟩, ⟨478, true, (180697/1000000)⟩, ⟨26, true, (187259/1000000)⟩, ⟨256, true, (6899/50000)⟩, ⟨47, true, (6383/40000)⟩, ⟨36, true, (73043/500000)⟩, ⟨237, true, (203119/1000000)⟩, ⟨58, true, (371721/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 80, [54, 40, 24, 106, 17, 34, 75], ⟨257, true, (175499/1000000)⟩⟩, ⟨.polynomial 27, [55, 83, 25, 40, 18, 84, 76], ⟨127, true, (169281/1000000)⟩⟩, ⟨.polynomial 83, [98, 106, 32, 93, 49, 16, 81], ⟨168, true, (21099/125000)⟩⟩, ⟨.polynomial 96, [112, 58, 108, 45, 20, 86, 41], ⟨129, true, (169281/1000000)⟩⟩, ⟨.polynomial 97, [57, 87, 34, 24, 51, 5, 73], ⟨78, true, (12711/50000)⟩⟩, ⟨.polynomial 31, [103, 18, 109, 102, 59, 86, 68], ⟨789, true, (179389/1000000)⟩⟩, ⟨.polynomial 34, [8, 110, 104], ⟨28, true, (373259/1000000)⟩⟩, ⟨.polynomial 34, [9, 87, 111], ⟨268, false, (100353/500000)⟩⟩]
def state57 : List Endpoint := [⟨268, false, (100353/500000)⟩, ⟨28, true, (373259/1000000)⟩, ⟨789, true, (179389/1000000)⟩, ⟨78, true, (12711/50000)⟩, ⟨129, true, (169281/1000000)⟩, ⟨168, true, (21099/125000)⟩, ⟨127, true, (169281/1000000)⟩, ⟨257, true, (175499/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨268, false, (100353/500000)⟩, ⟨28, true, (373259/1000000)⟩, ⟨789, true, (179389/1000000)⟩, ⟨78, true, (12711/50000)⟩, ⟨129, true, (169281/1000000)⟩, ⟨168, true, (21099/125000)⟩, ⟨127, true, (169281/1000000)⟩, ⟨257, true, (175499/1000000)⟩, ⟨46, true, (241183/1000000)⟩, ⟨478, true, (180697/1000000)⟩, ⟨26, true, (187259/1000000)⟩, ⟨256, true, (6899/50000)⟩, ⟨47, true, (6383/40000)⟩, ⟨36, true, (73043/500000)⟩, ⟨237, true, (203119/1000000)⟩, ⟨58, true, (371721/1000000)⟩, ⟨479, true, (146137/1000000)⟩, ⟨589, true, (72363/500000)⟩, ⟨689, true, (59789/250000)⟩, ⟨568, true, (144009/1000000)⟩, ⟨137, true, (85729/500000)⟩, ⟨79, true, (12967/125000)⟩, ⟨468, true, (114163/1000000)⟩, ⟨489, true, (151669/1000000)⟩, ⟨29, true, (155493/1000000)⟩, ⟨24, true, (14483/50000)⟩, ⟨347, true, (98499/250000)⟩, ⟨269, true, (371629/1000000)⟩, ⟨15, true, (77369/250000)⟩, ⟨37, true, (348713/1000000)⟩, ⟨278, false, (72331/125000)⟩, ⟨17, true, (30869/250000)⟩, ⟨579, true, (62467/500000)⟩, ⟨278, true, (212673/500000)⟩, ⟨247, true, (137537/500000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 31, 33, 37, 40, 44, 47, 48, 50, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 106, [13, 8, 71], ⟨34, true, (480269/1000000)⟩⟩, ⟨.polynomial 84, [14, 81, 68], ⟨38, true, (166043/500000)⟩⟩, ⟨.polynomial 98, [31, 23, 67], ⟨39, true, (545449/1000000)⟩⟩, ⟨.polynomial 35, [15, 34, 65], ⟨14, true, (376051/1000000)⟩⟩, ⟨.polynomial 36, [16, 25, 20], ⟨49, true, (51181/125000)⟩⟩, ⟨.polynomial 38, [8, 26, 7], ⟨89, true, (107469/200000)⟩⟩, ⟨.polynomial 39, [20, 79, 71], ⟨239, true, (389119/1000000)⟩⟩, ⟨.polynomial 85, [82, 81, 29], ⟨248, true, (300163/1000000)⟩⟩]
def state58 : List Endpoint := [⟨248, true, (300163/1000000)⟩, ⟨239, true, (389119/1000000)⟩, ⟨89, true, (107469/200000)⟩, ⟨49, true, (51181/125000)⟩, ⟨14, true, (376051/1000000)⟩, ⟨39, true, (545449/1000000)⟩, ⟨38, true, (166043/500000)⟩, ⟨34, true, (480269/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 40, [42, 81, 24], ⟨249, true, (514211/1000000)⟩⟩, ⟨.polynomial 41, [20, 83, 28], ⟨258, true, (374989/1000000)⟩⟩, ⟨.polynomial 100, [17, 83, 42], ⟨259, true, (393433/1000000)⟩⟩, ⟨.polynomial 43, [85, 38, 29], ⟨289, true, (140757/200000)⟩⟩, ⟨.polynomial 45, [57, 32, 74], ⟨347, false, (597857/1000000)⟩⟩, ⟨.polynomial 47, [75, 22, 72], ⟨148, true, (366697/1000000)⟩⟩, ⟨.polynomial 48, [73, 72, 16], ⟨189, true, (365389/1000000)⟩⟩, ⟨.polynomial 50, [16, 45], ⟨27, true, (162129/1000000)⟩⟩]
def state59 : List Endpoint := [⟨27, true, (162129/1000000)⟩, ⟨189, true, (365389/1000000)⟩, ⟨148, true, (366697/1000000)⟩, ⟨347, false, (597857/1000000)⟩, ⟨289, true, (140757/200000)⟩, ⟨259, true, (393433/1000000)⟩, ⟨258, true, (374989/1000000)⟩, ⟨249, true, (514211/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 52, [1, 57], ⟨149, true, (133659/1000000)⟩⟩, ⟨.polynomial 54, [45], ⟨13, true, (77369/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [74, 92, 98, 28, 42, 64], ⟨269, false, (498799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [75, 93, 99, 29, 14, 10, 42], ⟨469, true, (54323/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [76, 94, 100, 30, 35, 10], ⟨568, true, (28877/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [77, 95, 101, 31, 24, 54], ⟨678, true, (131401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [78, 96, 102, 32, 16, 10], ⟨689, true, (119993/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [77, 90, 103, 36, 19, 95, 9], ⟨146, true, (214309/500000)⟩⟩]
def state60 : List Endpoint := [⟨146, true, (214309/500000)⟩, ⟨689, true, (119993/500000)⟩, ⟨678, true, (131401/1000000)⟩, ⟨568, true, (28877/200000)⟩, ⟨469, true, (54323/200000)⟩, ⟨269, false, (498799/1000000)⟩, ⟨13, true, (77369/250000)⟩, ⟨149, true, (133659/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [78, 91, 104, 37, 36, 50, 33], ⟨467, true, (104397/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [78, 86, 56, 107, 50, 102, 101], ⟨247, true, (275341/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [78, 58, 47, 108, 36, 37, 53], ⟨267, true, (93089/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [79, 59, 48, 109, 28, 17, 15], ⟨278, true, (213349/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [78, 99, 103, 107, 12, 57, 40], ⟨67, true, (188543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [78, 91, 35, 3, 18, 92, 89], ⟨579, true, (25033/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [78, 46, 103, 4, 115, 26, 111], ⟨17, true, (4941/40000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [12, 88, 104, 4, 32, 111, 82], ⟨78, false, (416577/1000000)⟩⟩]
def state61 : List Endpoint := [⟨78, false, (416577/1000000)⟩, ⟨17, true, (4941/40000)⟩, ⟨579, true, (25033/200000)⟩, ⟨67, true, (188543/1000000)⟩, ⟨278, true, (213349/500000)⟩, ⟨267, true, (93089/500000)⟩, ⟨247, true, (275341/1000000)⟩, ⟨467, true, (104397/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 2,6, true⟩, [13, 89, 105, 5, 13], ⟨267, false, (312799/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [14, 90, 106, 6, 33, 79], ⟨278, false, (578211/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [15, 91, 107, 7, 111, 69, 97], ⟨457, true, (60743/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [16, 92, 108, 8, 26, 15], ⟨479, true, (29303/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [17, 93, 109, 9, 26, 15, 53], ⟨578, true, (187507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [24, 12, 105, 108, 109, 57], ⟨136, true, (67313/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [78, 40, 96, 97, 20, 36, 35], ⟨37, true, (87321/250000)⟩⟩, ⟨.polynomial 57, [0, 60, 104], ⟨39, true, (27301/50000)⟩⟩]
def state62 : List Endpoint := [⟨39, true, (27301/50000)⟩, ⟨37, true, (87321/250000)⟩, ⟨136, true, (67313/500000)⟩, ⟨578, true, (187507/1000000)⟩, ⟨479, true, (29303/200000)⟩, ⟨457, true, (60743/500000)⟩, ⟨278, false, (578211/1000000)⟩, ⟨267, false, (312799/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨39, true, (27301/50000)⟩, ⟨37, true, (87321/250000)⟩, ⟨136, true, (67313/500000)⟩, ⟨578, true, (187507/1000000)⟩, ⟨479, true, (29303/200000)⟩, ⟨457, true, (60743/500000)⟩, ⟨278, false, (578211/1000000)⟩, ⟨267, false, (312799/1000000)⟩, ⟨78, false, (416577/1000000)⟩, ⟨17, true, (4941/40000)⟩, ⟨579, true, (25033/200000)⟩, ⟨67, true, (188543/1000000)⟩, ⟨278, true, (213349/500000)⟩, ⟨267, true, (93089/500000)⟩, ⟨247, true, (275341/1000000)⟩, ⟨467, true, (104397/500000)⟩, ⟨146, true, (214309/500000)⟩, ⟨689, true, (119993/500000)⟩, ⟨678, true, (131401/1000000)⟩, ⟨568, true, (28877/200000)⟩, ⟨469, true, (54323/200000)⟩, ⟨269, false, (498799/1000000)⟩, ⟨13, true, (77369/250000)⟩, ⟨149, true, (133659/1000000)⟩, ⟨27, true, (162129/1000000)⟩, ⟨148, true, (366697/1000000)⟩, ⟨248, true, (300163/1000000)⟩, ⟨239, true, (389119/1000000)⟩, ⟨89, true, (107469/200000)⟩, ⟨38, true, (166043/500000)⟩, ⟨34, true, (480269/1000000)⟩, ⟨28, true, (373259/1000000)⟩, ⟨789, true, (179389/1000000)⟩, ⟨78, true, (12711/50000)⟩, ⟨129, true, (169281/1000000)⟩, ⟨168, true, (21099/125000)⟩, ⟨257, true, (175499/1000000)⟩, ⟨256, true, (6899/50000)⟩, ⟨47, true, (6383/40000)⟩, ⟨58, true, (371721/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 32, 33, 34, 38, 39, 41, 42, 43, 44, 45, 47, 51, 52, 55, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 58, [38, 9, 67], ⟨14, true, (3761/10000)⟩⟩, ⟨.polynomial 59, [88, 10, 67], ⟨15, true, (12381/40000)⟩⟩, ⟨.polynomial 87, [16, 80, 6], ⟨249, true, (64357/125000)⟩⟩, ⟨.polynomial 63, [40, 82, 22], ⟨258, true, (75073/200000)⟩⟩, ⟨.polynomial 101, [40, 82, 14], ⟨259, true, (6151/15625)⟩⟩, ⟨.polynomial 89, [18, 83, 67], ⟨269, true, (186089/500000)⟩⟩, ⟨.polynomial 102, [85, 0, 23], ⟨289, true, (176291/250000)⟩⟩, ⟨.polynomial 64, [83, 80, 22], ⟨347, true, (197397/500000)⟩⟩]
def state63 : List Endpoint := [⟨347, true, (197397/500000)⟩, ⟨289, true, (176291/250000)⟩, ⟨269, true, (186089/500000)⟩, ⟨259, true, (6151/15625)⟩, ⟨258, true, (75073/200000)⟩, ⟨249, true, (64357/125000)⟩, ⟨15, true, (12381/40000)⟩, ⟨14, true, (3761/10000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 65, [84, 79, 28], ⟨349, true, (91523/200000)⟩⟩, ⟨.polynomial 66, [11, 81, 44], ⟨138, true, (198209/500000)⟩⟩, ⟨.polynomial 67, [83, 82, 28], ⟨378, true, (317401/1000000)⟩⟩, ⟨.polynomial 1, [83, 82, 28], ⟨389, true, (212993/500000)⟩⟩, ⟨.polynomial 3, [102, 38, 43, 93, 64], ⟨24, true, (58083/200000)⟩⟩, ⟨.polynomial 4, [103, 6, 44, 47, 65], ⟨29, true, (2449/15625)⟩⟩, ⟨.polynomial 72, [83, 37, 82, 39, 56], ⟨489, true, (38017/250000)⟩⟩, ⟨.polynomial 103, [37, 40, 14, 5, 65], ⟨18, true, (152251/500000)⟩⟩]
def state64 : List Endpoint := [⟨18, true, (152251/500000)⟩, ⟨489, true, (38017/250000)⟩, ⟨29, true, (2449/15625)⟩, ⟨24, true, (58083/200000)⟩, ⟨389, true, (212993/500000)⟩, ⟨378, true, (317401/1000000)⟩, ⟨138, true, (198209/500000)⟩, ⟨349, true, (91523/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 74, [96, 51, 95, 32, 57], ⟨468, true, (57177/500000)⟩⟩, ⟨.polynomial 90, [41, 79, 28, 95, 24], ⟨79, true, (5213/50000)⟩⟩, ⟨.polynomial 91, [19, 82, 27, 7, 26], ⟨137, true, (172093/1000000)⟩⟩, ⟨.polynomial 12, [58, 98, 104, 15, 80], ⟨568, true, (144457/1000000)⟩⟩, ⟨.polynomial 13, [105, 13, 48, 99, 81], ⟨689, true, (240253/1000000)⟩⟩, ⟨.polynomial 15, [16, 6, 14, 89, 74], ⟨589, true, (72733/500000)⟩⟩, ⟨.polynomial 92, [19, 84, 100, 42, 43], ⟨479, true, (29327/200000)⟩⟩, ⟨.polynomial 104, [48, 112, 13, 111, 98, 21, 73], ⟨58, true, (372537/1000000)⟩⟩]
def state65 : List Endpoint := [⟨58, true, (372537/1000000)⟩, ⟨479, true, (29327/200000)⟩, ⟨589, true, (72733/500000)⟩, ⟨689, true, (240253/1000000)⟩, ⟨568, true, (144457/1000000)⟩, ⟨137, true, (172093/1000000)⟩, ⟨79, true, (5213/50000)⟩, ⟨468, true, (57177/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 107, [94, 55, 102, 53, 51, 57, 80], ⟨237, true, (102451/500000)⟩⟩, ⟨.polynomial 94, [98, 56, 36, 108, 26, 104, 31], ⟨36, true, (146539/1000000)⟩⟩, ⟨.polynomial 23, [114, 7, 31, 48, 113, 103, 75], ⟨47, true, (639/4000)⟩⟩, ⟨.polynomial 78, [109, 29, 67, 70, 107, 101, 77], ⟨256, true, (138083/1000000)⟩⟩, ⟨.polynomial 24, [107, 28, 113, 55, 59, 99, 75], ⟨26, true, (2349/12500)⟩⟩, ⟨.polynomial 79, [96, 17, 93, 20, 54, 99, 77], ⟨478, true, (181189/1000000)⟩⟩, ⟨.polynomial 105, [120, 13, 14, 110, 61, 46, 82], ⟨46, true, (30269/125000)⟩⟩, ⟨.polynomial 80, [62, 41, 24, 118, 17, 34, 87], ⟨257, true, (176467/1000000)⟩⟩]
def state66 : List Endpoint := [⟨257, true, (176467/1000000)⟩, ⟨46, true, (30269/125000)⟩, ⟨478, true, (181189/1000000)⟩, ⟨26, true, (2349/12500)⟩, ⟨256, true, (138083/1000000)⟩, ⟨47, true, (639/4000)⟩, ⟨36, true, (146539/1000000)⟩, ⟨237, true, (102451/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨257, true, (176467/1000000)⟩, ⟨46, true, (30269/125000)⟩, ⟨478, true, (181189/1000000)⟩, ⟨26, true, (2349/12500)⟩, ⟨256, true, (138083/1000000)⟩, ⟨47, true, (639/4000)⟩, ⟨36, true, (146539/1000000)⟩, ⟨237, true, (102451/500000)⟩, ⟨58, true, (372537/1000000)⟩, ⟨479, true, (29327/200000)⟩, ⟨589, true, (72733/500000)⟩, ⟨689, true, (240253/1000000)⟩, ⟨568, true, (144457/1000000)⟩, ⟨137, true, (172093/1000000)⟩, ⟨79, true, (5213/50000)⟩, ⟨468, true, (57177/500000)⟩, ⟨489, true, (38017/250000)⟩, ⟨29, true, (2449/15625)⟩, ⟨24, true, (58083/200000)⟩, ⟨378, true, (317401/1000000)⟩, ⟨347, true, (197397/500000)⟩, ⟨289, true, (176291/250000)⟩, ⟨269, true, (186089/500000)⟩, ⟨15, true, (12381/40000)⟩, ⟨14, true, (3761/10000)⟩, ⟨37, true, (87321/250000)⟩, ⟨278, false, (578211/1000000)⟩, ⟨78, false, (416577/1000000)⟩, ⟨17, true, (4941/40000)⟩, ⟨579, true, (25033/200000)⟩, ⟨278, true, (213349/500000)⟩, ⟨247, true, (275341/1000000)⟩, ⟨13, true, (77369/250000)⟩, ⟨34, true, (480269/1000000)⟩, ⟨28, true, (373259/1000000)⟩, ⟨789, true, (179389/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 24, 25, 26, 30, 31, 33, 38, 40, 41, 42, 44, 46, 54, 62, 63, 64, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 27, [34, 59, 21, 28, 17, 60, 52], ⟨127, true, (1359/8000)⟩⟩, ⟨.polynomial 83, [74, 82, 25, 69, 33, 16, 57], ⟨168, true, (5279/31250)⟩⟩, ⟨.polynomial 96, [88, 37, 84, 32, 19, 62, 29], ⟨129, true, (85149/500000)⟩⟩, ⟨.polynomial 97, [36, 63, 27, 22, 35, 5, 49], ⟨78, true, (127629/500000)⟩⟩, ⟨.polynomial 31, [79, 18, 85, 78, 38, 62, 44], ⟨789, true, (179879/1000000)⟩⟩, ⟨.polynomial 34, [8, 86, 80], ⟨28, true, (2337/6250)⟩⟩, ⟨.polynomial 34, [9, 63, 87], ⟨268, false, (40009/200000)⟩⟩, ⟨.polynomial 106, [13, 8, 79], ⟨34, true, (481691/1000000)⟩⟩]
def state67 : List Endpoint := [⟨34, true, (481691/1000000)⟩, ⟨268, false, (40009/200000)⟩, ⟨28, true, (2337/6250)⟩, ⟨789, true, (179879/1000000)⟩, ⟨78, true, (127629/500000)⟩, ⟨129, true, (85149/500000)⟩, ⟨168, true, (5279/31250)⟩, ⟨127, true, (1359/8000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 84, [14, 89, 76], ⟨38, true, (332539/1000000)⟩⟩, ⟨.polynomial 98, [34, 23, 75], ⟨39, true, (34159/62500)⟩⟩, ⟨.polynomial 35, [15, 38, 73], ⟨14, true, (15051/40000)⟩⟩, ⟨.polynomial 36, [16, 25, 20], ⟨49, true, (82129/200000)⟩⟩, ⟨.polynomial 38, [8, 26, 7], ⟨89, true, (539397/1000000)⟩⟩, ⟨.polynomial 39, [20, 87, 79], ⟨239, true, (195451/500000)⟩⟩, ⟨.polynomial 85, [90, 89, 29], ⟨248, true, (150177/500000)⟩⟩, ⟨.polynomial 40, [46, 89, 24], ⟨249, true, (16093/31250)⟩⟩]
def state68 : List Endpoint := [⟨249, true, (16093/31250)⟩, ⟨248, true, (150177/500000)⟩, ⟨239, true, (195451/500000)⟩, ⟨89, true, (539397/1000000)⟩, ⟨49, true, (82129/200000)⟩, ⟨14, true, (15051/40000)⟩, ⟨39, true, (34159/62500)⟩, ⟨38, true, (332539/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 41, [20, 91, 28], ⟨258, true, (18777/50000)⟩⟩, ⟨.polynomial 100, [17, 91, 46], ⟨259, true, (49329/125000)⟩⟩, ⟨.polynomial 43, [93, 40, 29], ⟨289, true, (705431/1000000)⟩⟩, ⟨.polynomial 45, [65, 32, 82], ⟨347, false, (298611/500000)⟩⟩, ⟨.polynomial 47, [83, 22, 80], ⟨148, true, (367189/1000000)⟩⟩, ⟨.polynomial 48, [81, 80, 16], ⟨189, true, (365879/1000000)⟩⟩, ⟨.polynomial 50, [16, 48], ⟨27, true, (10161/62500)⟩⟩, ⟨.polynomial 52, [1, 65], ⟨149, true, (133839/1000000)⟩⟩]
def state69 : List Endpoint := [⟨149, true, (133839/1000000)⟩, ⟨27, true, (10161/62500)⟩, ⟨189, true, (365879/1000000)⟩, ⟨148, true, (367189/1000000)⟩, ⟨347, false, (298611/500000)⟩, ⟨289, true, (705431/1000000)⟩, ⟨259, true, (49329/125000)⟩, ⟨258, true, (18777/50000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 54, [47], ⟨13, true, (12381/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [82, 100, 106, 28, 42, 72], ⟨269, false, (498559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [83, 101, 107, 29, 14, 10, 42], ⟨469, true, (272239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [84, 102, 108, 30, 35, 10], ⟨568, true, (144649/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [85, 103, 109, 31, 24, 58], ⟨678, true, (16483/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [86, 104, 110, 32, 16, 10], ⟨689, true, (240701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [85, 98, 111, 36, 19, 103, 9], ⟨146, true, (42897/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [86, 99, 112, 37, 36, 51, 33], ⟨467, true, (104597/500000)⟩⟩]
def state70 : List Endpoint := [⟨467, true, (104597/500000)⟩, ⟨146, true, (42897/100000)⟩, ⟨689, true, (240701/1000000)⟩, ⟨678, true, (16483/125000)⟩, ⟨568, true, (144649/1000000)⟩, ⟨469, true, (272239/1000000)⟩, ⟨269, false, (498559/1000000)⟩, ⟨13, true, (12381/40000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [86, 94, 60, 115, 50, 110, 109], ⟨247, true, (275463/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [86, 62, 47, 116, 36, 37, 55], ⟨267, true, (186493/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [87, 63, 48, 117, 28, 17, 15], ⟨278, true, (427499/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [86, 107, 111, 115, 12, 60, 40], ⟨67, true, (188819/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [86, 99, 35, 3, 18, 100, 97], ⟨579, true, (125293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [86, 46, 111, 4, 123, 26, 119], ⟨17, true, (123549/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [12, 96, 112, 4, 32, 119, 90], ⟨78, false, (104067/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,6, true⟩, [13, 97, 113, 5, 13], ⟨267, false, (312559/1000000)⟩⟩]
def state71 : List Endpoint := [⟨267, false, (312559/1000000)⟩, ⟨78, false, (104067/250000)⟩, ⟨17, true, (123549/1000000)⟩, ⟨579, true, (125293/1000000)⟩, ⟨67, true, (188819/1000000)⟩, ⟨278, true, (427499/1000000)⟩, ⟨267, true, (186493/1000000)⟩, ⟨247, true, (275463/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨267, false, (312559/1000000)⟩, ⟨78, false, (104067/250000)⟩, ⟨17, true, (123549/1000000)⟩, ⟨579, true, (125293/1000000)⟩, ⟨67, true, (188819/1000000)⟩, ⟨278, true, (427499/1000000)⟩, ⟨267, true, (186493/1000000)⟩, ⟨247, true, (275463/1000000)⟩, ⟨467, true, (104597/500000)⟩, ⟨146, true, (42897/100000)⟩, ⟨689, true, (240701/1000000)⟩, ⟨678, true, (16483/125000)⟩, ⟨568, true, (144649/1000000)⟩, ⟨469, true, (272239/1000000)⟩, ⟨269, false, (498559/1000000)⟩, ⟨13, true, (12381/40000)⟩, ⟨149, true, (133839/1000000)⟩, ⟨27, true, (10161/62500)⟩, ⟨148, true, (367189/1000000)⟩, ⟨347, false, (298611/500000)⟩, ⟨258, true, (18777/50000)⟩, ⟨249, true, (16093/31250)⟩, ⟨248, true, (150177/500000)⟩, ⟨239, true, (195451/500000)⟩, ⟨89, true, (539397/1000000)⟩, ⟨39, true, (34159/62500)⟩, ⟨38, true, (332539/1000000)⟩, ⟨34, true, (481691/1000000)⟩, ⟨268, false, (40009/200000)⟩, ⟨28, true, (2337/6250)⟩, ⟨789, true, (179879/1000000)⟩, ⟨78, true, (127629/500000)⟩, ⟨129, true, (85149/500000)⟩, ⟨168, true, (5279/31250)⟩, ⟨257, true, (176467/1000000)⟩, ⟨256, true, (138083/1000000)⟩, ⟨47, true, (639/4000)⟩, ⟨58, true, (372537/1000000)⟩, ⟨589, true, (72733/500000)⟩, ⟨137, true, (172093/1000000)⟩, ⟨79, true, (5213/50000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 44, 45, 48, 50, 53, 54, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [14, 63, 79, 6, 28, 52], ⟨278, false, (577951/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [15, 64, 80, 7, 84, 42, 70], ⟨457, true, (243/2000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [16, 65, 81, 8, 23, 15], ⟨479, true, (29369/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [17, 66, 82, 9, 23, 15, 41], ⟨578, true, (23503/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [23, 12, 78, 81, 82, 43], ⟨136, true, (33717/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [51, 35, 69, 70, 20, 31, 30], ⟨37, true, (349557/1000000)⟩⟩, ⟨.polynomial 57, [0, 46, 77], ⟨39, true, (546817/1000000)⟩⟩, ⟨.polynomial 58, [43, 9, 75], ⟨14, true, (376299/1000000)⟩⟩]
def state72 : List Endpoint := [⟨14, true, (376299/1000000)⟩, ⟨39, true, (546817/1000000)⟩, ⟨37, true, (349557/1000000)⟩, ⟨136, true, (33717/250000)⟩, ⟨578, true, (23503/125000)⟩, ⟨479, true, (29369/200000)⟩, ⟨457, true, (243/2000)⟩, ⟨278, false, (577951/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 59, [96, 10, 75], ⟨15, true, (309549/1000000)⟩⟩, ⟨.polynomial 87, [16, 88, 6], ⟨249, true, (128827/250000)⟩⟩, ⟨.polynomial 63, [45, 90, 22], ⟨258, true, (93933/250000)⟩⟩, ⟨.polynomial 101, [45, 90, 14], ⟨259, true, (9869/25000)⟩⟩, ⟨.polynomial 89, [18, 91, 75], ⟨269, true, (372493/1000000)⟩⟩, ⟨.polynomial 102, [93, 0, 23], ⟨289, true, (353097/500000)⟩⟩, ⟨.polynomial 64, [91, 88, 22], ⟨347, true, (197597/500000)⟩⟩, ⟨.polynomial 65, [92, 87, 28], ⟨349, true, (458239/1000000)⟩⟩]
def state73 : List Endpoint := [⟨349, true, (458239/1000000)⟩, ⟨347, true, (197597/500000)⟩, ⟨289, true, (353097/500000)⟩, ⟨269, true, (372493/1000000)⟩, ⟨259, true, (9869/25000)⟩, ⟨258, true, (93933/250000)⟩, ⟨249, true, (128827/250000)⟩, ⟨15, true, (309549/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 66, [11, 89, 49], ⟨138, true, (99199/250000)⟩⟩, ⟨.polynomial 67, [91, 90, 28], ⟨378, true, (39733/125000)⟩⟩, ⟨.polynomial 1, [91, 90, 28], ⟨389, true, (426701/1000000)⟩⟩, ⟨.polynomial 3, [110, 41, 48, 101, 72], ⟨24, true, (29089/100000)⟩⟩, ⟨.polynomial 4, [111, 6, 49, 52, 73], ⟨29, true, (39363/250000)⟩⟩, ⟨.polynomial 72, [91, 37, 90, 39, 64], ⟨489, true, (152273/1000000)⟩⟩, ⟨.polynomial 103, [37, 40, 14, 5, 73], ⟨18, true, (76239/250000)⟩⟩, ⟨.polynomial 74, [104, 56, 103, 32, 65], ⟨468, true, (114447/1000000)⟩⟩]
def state74 : List Endpoint := [⟨468, true, (114447/1000000)⟩, ⟨18, true, (76239/250000)⟩, ⟨489, true, (152273/1000000)⟩, ⟨29, true, (39363/250000)⟩, ⟨24, true, (29089/100000)⟩, ⟨389, true, (426701/1000000)⟩, ⟨378, true, (39733/125000)⟩, ⟨138, true, (99199/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 90, [41, 87, 28, 103, 24], ⟨79, true, (20911/200000)⟩⟩, ⟨.polynomial 91, [19, 90, 27, 7, 26], ⟨137, true, (86219/500000)⟩⟩, ⟨.polynomial 12, [63, 106, 112, 15, 88], ⟨568, true, (72343/500000)⟩⟩, ⟨.polynomial 13, [113, 13, 51, 107, 89], ⟨689, true, (240849/1000000)⟩⟩, ⟨.polynomial 15, [16, 6, 14, 97, 82], ⟨589, true, (18233/125000)⟩⟩, ⟨.polynomial 92, [19, 92, 108, 42, 43], ⟨479, true, (146907/1000000)⟩⟩, ⟨.polynomial 104, [48, 120, 13, 119, 106, 21, 81], ⟨58, true, (372959/1000000)⟩⟩, ⟨.polynomial 107, [102, 60, 110, 57, 54, 62, 88], ⟨237, true, (206101/1000000)⟩⟩]
def state75 : List Endpoint := [⟨237, true, (206101/1000000)⟩, ⟨58, true, (372959/1000000)⟩, ⟨479, true, (146907/1000000)⟩, ⟨589, true, (18233/125000)⟩, ⟨689, true, (240849/1000000)⟩, ⟨568, true, (72343/500000)⟩, ⟨137, true, (86219/500000)⟩, ⟨79, true, (20911/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨237, true, (206101/1000000)⟩, ⟨58, true, (372959/1000000)⟩, ⟨479, true, (146907/1000000)⟩, ⟨589, true, (18233/125000)⟩, ⟨689, true, (240849/1000000)⟩, ⟨568, true, (72343/500000)⟩, ⟨137, true, (86219/500000)⟩, ⟨79, true, (20911/200000)⟩, ⟨468, true, (114447/1000000)⟩, ⟨18, true, (76239/250000)⟩, ⟨489, true, (152273/1000000)⟩, ⟨29, true, (39363/250000)⟩, ⟨24, true, (29089/100000)⟩, ⟨389, true, (426701/1000000)⟩, ⟨378, true, (39733/125000)⟩, ⟨349, true, (458239/1000000)⟩, ⟨347, true, (197597/500000)⟩, ⟨289, true, (353097/500000)⟩, ⟨269, true, (372493/1000000)⟩, ⟨15, true, (309549/1000000)⟩, ⟨14, true, (376299/1000000)⟩, ⟨39, true, (546817/1000000)⟩, ⟨37, true, (349557/1000000)⟩, ⟨136, true, (33717/250000)⟩, ⟨578, true, (23503/125000)⟩, ⟨457, true, (243/2000)⟩, ⟨278, false, (577951/1000000)⟩, ⟨78, false, (104067/250000)⟩, ⟨17, true, (123549/1000000)⟩, ⟨579, true, (125293/1000000)⟩, ⟨67, true, (188819/1000000)⟩, ⟨278, true, (427499/1000000)⟩, ⟨247, true, (275463/1000000)⟩, ⟨146, true, (42897/100000)⟩, ⟨13, true, (12381/40000)⟩, ⟨148, true, (367189/1000000)⟩, ⟨239, true, (195451/500000)⟩, ⟨34, true, (481691/1000000)⟩, ⟨28, true, (2337/6250)⟩, ⟨789, true, (179879/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 39, 41, 47, 50, 55, 59, 61, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 94, [73, 38, 30, 83, 22, 79, 26], ⟨36, true, (367/2500)⟩⟩, ⟨.polynomial 23, [89, 7, 26, 35, 88, 78, 50], ⟨47, true, (159843/1000000)⟩⟩, ⟨.polynomial 78, [84, 25, 42, 45, 82, 76, 52], ⟨256, true, (6907/50000)⟩⟩, ⟨.polynomial 24, [82, 24, 88, 39, 41, 74, 50], ⟨26, true, (37677/200000)⟩⟩, ⟨.polynomial 79, [71, 17, 68, 19, 39, 74, 52], ⟨478, true, (90727/500000)⟩⟩, ⟨.polynomial 105, [94, 13, 14, 85, 43, 38, 57], ⟨46, true, (242719/1000000)⟩⟩, ⟨.polynomial 80, [44, 35, 23, 93, 17, 30, 62], ⟨257, true, (88509/500000)⟩⟩, ⟨.polynomial 27, [45, 70, 24, 35, 18, 71, 63], ⟨127, true, (85107/500000)⟩⟩]
def state76 : List Endpoint := [⟨127, true, (85107/500000)⟩, ⟨257, true, (88509/500000)⟩, ⟨46, true, (242719/1000000)⟩, ⟨478, true, (90727/500000)⟩, ⟨26, true, (37677/200000)⟩, ⟨256, true, (6907/50000)⟩, ⟨47, true, (159843/1000000)⟩, ⟨36, true, (367/2500)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 83, [85, 93, 28, 80, 42, 16, 68], ⟨168, true, (84497/500000)⟩⟩, ⟨.polynomial 96, [98, 48, 95, 40, 20, 73, 36], ⟨129, true, (170873/1000000)⟩⟩, ⟨.polynomial 97, [47, 74, 30, 24, 44, 5, 60], ⟨78, true, (15987/62500)⟩⟩, ⟨.polynomial 31, [90, 18, 96, 89, 49, 73, 55], ⟨789, true, (180181/1000000)⟩⟩, ⟨.polynomial 34, [8, 97, 91], ⟨28, true, (74877/200000)⟩⟩, ⟨.polynomial 34, [9, 74, 98], ⟨268, false, (9979/50000)⟩⟩, ⟨.polynomial 106, [13, 8, 90], ⟨34, true, (482519/1000000)⟩⟩, ⟨.polynomial 84, [14, 100, 87], ⟨38, true, (208/625)⟩⟩]
def state77 : List Endpoint := [⟨38, true, (208/625)⟩, ⟨34, true, (482519/1000000)⟩, ⟨268, false, (9979/50000)⟩, ⟨28, true, (74877/200000)⟩, ⟨789, true, (180181/1000000)⟩, ⟨78, true, (15987/62500)⟩, ⟨129, true, (170873/1000000)⟩, ⟨168, true, (84497/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 98, [38, 23, 86], ⟨39, true, (68389/125000)⟩⟩, ⟨.polynomial 35, [15, 45, 84], ⟨14, true, (47049/125000)⟩⟩, ⟨.polynomial 36, [16, 25, 20], ⟨49, true, (82261/200000)⟩⟩, ⟨.polynomial 38, [8, 26, 7], ⟨89, true, (33783/62500)⟩⟩, ⟨.polynomial 39, [20, 98, 90], ⟨239, true, (392101/1000000)⟩⟩, ⟨.polynomial 85, [101, 100, 29], ⟨248, true, (300447/1000000)⟩⟩, ⟨.polynomial 40, [54, 100, 24], ⟨249, true, (51537/100000)⟩⟩, ⟨.polynomial 41, [20, 102, 28], ⟨258, true, (187913/500000)⟩⟩]
def state78 : List Endpoint := [⟨258, true, (187913/500000)⟩, ⟨249, true, (51537/100000)⟩, ⟨248, true, (300447/1000000)⟩, ⟨239, true, (392101/1000000)⟩, ⟨89, true, (33783/62500)⟩, ⟨49, true, (82261/200000)⟩, ⟨14, true, (47049/125000)⟩, ⟨39, true, (68389/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 100, [17, 102, 53], ⟨259, true, (395311/1000000)⟩⟩, ⟨.polynomial 43, [104, 43, 29], ⟨289, true, (353171/500000)⟩⟩, ⟨.polynomial 45, [76, 32, 93], ⟨347, false, (596877/1000000)⟩⟩, ⟨.polynomial 47, [94, 22, 91], ⟨148, true, (183727/500000)⟩⟩, ⟨.polynomial 48, [92, 91, 16], ⟨189, true, (366181/1000000)⟩⟩, ⟨.polynomial 50, [16, 55], ⟨27, true, (162873/1000000)⟩⟩, ⟨.polynomial 52, [1, 76], ⟨149, true, (133949/1000000)⟩⟩, ⟨.polynomial 54, [50], ⟨13, true, (309549/1000000)⟩⟩]
def state79 : List Endpoint := [⟨13, true, (309549/1000000)⟩, ⟨149, true, (133949/1000000)⟩, ⟨27, true, (162873/1000000)⟩, ⟨189, true, (366181/1000000)⟩, ⟨148, true, (183727/500000)⟩, ⟨347, false, (596877/1000000)⟩, ⟨289, true, (353171/500000)⟩, ⟨259, true, (395311/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [93, 111, 117, 28, 43, 83], ⟨269, false, (24921/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [94, 112, 118, 29, 14, 10, 43], ⟨469, true, (34071/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [95, 113, 119, 30, 35, 10], ⟨568, true, (72393/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [96, 114, 120, 31, 24, 66], ⟨678, true, (66061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [97, 115, 121, 32, 16, 10], ⟨689, true, (30137/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [96, 109, 122, 36, 19, 114, 9], ⟨146, true, (429159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [97, 110, 123, 37, 36, 54, 33], ⟨467, true, (41881/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [97, 105, 67, 126, 51, 121, 120], ⟨247, true, (275539/1000000)⟩⟩]
def state80 : List Endpoint := [⟨247, true, (275539/1000000)⟩, ⟨467, true, (41881/200000)⟩, ⟨146, true, (429159/1000000)⟩, ⟨689, true, (30137/125000)⟩, ⟨678, true, (66061/500000)⟩, ⟨568, true, (72393/500000)⟩, ⟨469, true, (34071/125000)⟩, ⟨269, false, (24921/50000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨247, true, (275539/1000000)⟩, ⟨467, true, (41881/200000)⟩, ⟨146, true, (429159/1000000)⟩, ⟨689, true, (30137/125000)⟩, ⟨678, true, (66061/500000)⟩, ⟨568, true, (72393/500000)⟩, ⟨469, true, (34071/125000)⟩, ⟨269, false, (24921/50000)⟩, ⟨13, true, (309549/1000000)⟩, ⟨149, true, (133949/1000000)⟩, ⟨27, true, (162873/1000000)⟩, ⟨148, true, (183727/500000)⟩, ⟨347, false, (596877/1000000)⟩, ⟨289, true, (353171/500000)⟩, ⟨259, true, (395311/1000000)⟩, ⟨258, true, (187913/500000)⟩, ⟨249, true, (51537/100000)⟩, ⟨248, true, (300447/1000000)⟩, ⟨239, true, (392101/1000000)⟩, ⟨89, true, (33783/62500)⟩, ⟨14, true, (47049/125000)⟩, ⟨39, true, (68389/125000)⟩, ⟨38, true, (208/625)⟩, ⟨34, true, (482519/1000000)⟩, ⟨268, false, (9979/50000)⟩, ⟨28, true, (74877/200000)⟩, ⟨789, true, (180181/1000000)⟩, ⟨78, true, (15987/62500)⟩, ⟨129, true, (170873/1000000)⟩, ⟨168, true, (84497/500000)⟩, ⟨127, true, (85107/500000)⟩, ⟨26, true, (37677/200000)⟩, ⟨256, true, (6907/50000)⟩, ⟨47, true, (159843/1000000)⟩, ⟨479, true, (146907/1000000)⟩, ⟨589, true, (18233/125000)⟩, ⟨137, true, (86219/500000)⟩, ⟨79, true, (20911/200000)⟩, ⟨269, true, (372493/1000000)⟩, ⟨37, true, (349557/1000000)⟩, ⟨579, true, (125293/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 37, 38, 42, 43, 46, 47, 58, 62, 69, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [57, 40, 37, 87, 31, 32, 38], ⟨267, true, (186691/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [58, 41, 38, 88, 26, 16, 14], ⟨278, true, (107001/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 78, 82, 86, 12, 41, 35], ⟨67, true, (18897/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 70, 33, 3, 17, 71, 68], ⟨579, true, (62683/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 38, 82, 4, 93, 24, 90], ⟨17, true, (61781/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [12, 67, 83, 4, 30, 90, 61], ⟨78, false, (416073/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,6, true⟩, [13, 68, 84, 5, 13], ⟨267, false, (15621/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [14, 69, 85, 6, 31, 58], ⟨278, false, (115557/200000)⟩⟩]
def state81 : List Endpoint := [⟨278, false, (115557/200000)⟩, ⟨267, false, (15621/50000)⟩, ⟨78, false, (416073/1000000)⟩, ⟨17, true, (61781/500000)⟩, ⟨579, true, (62683/500000)⟩, ⟨67, true, (18897/100000)⟩, ⟨278, true, (107001/250000)⟩, ⟨267, true, (186691/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [15, 70, 86, 7, 90, 49, 76], ⟨457, true, (30377/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [16, 71, 87, 8, 25, 15], ⟨479, true, (147021/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [17, 72, 88, 9, 25, 15, 45], ⟨578, true, (188299/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [23, 12, 84, 87, 88, 47], ⟨136, true, (27/200)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [58, 38, 75, 76, 20, 34, 33], ⟨37, true, (349701/1000000)⟩⟩, ⟨.polynomial 57, [0, 50, 83], ⟨39, true, (68407/125000)⟩⟩, ⟨.polynomial 58, [47, 9, 81], ⟨14, true, (75281/200000)⟩⟩, ⟨.polynomial 59, [102, 10, 81], ⟨15, true, (154781/500000)⟩⟩]
def state82 : List Endpoint := [⟨15, true, (154781/500000)⟩, ⟨14, true, (75281/200000)⟩, ⟨39, true, (68407/125000)⟩, ⟨37, true, (349701/1000000)⟩, ⟨136, true, (27/200)⟩, ⟨578, true, (188299/1000000)⟩, ⟨479, true, (147021/1000000)⟩, ⟨457, true, (30377/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 87, [16, 94, 6], ⟨249, true, (12889/25000)⟩⟩, ⟨.polynomial 89, [16, 95, 79], ⟨269, true, (372691/1000000)⟩⟩, ⟨.polynomial 102, [97, 0, 21], ⟨289, true, (706787/1000000)⟩⟩, ⟨.polynomial 65, [95, 90, 25], ⟨349, true, (57321/125000)⟩⟩, ⟨.polynomial 66, [8, 92, 49], ⟨138, true, (198497/500000)⟩⟩, ⟨.polynomial 67, [94, 93, 25], ⟨378, true, (159061/500000)⟩⟩, ⟨.polynomial 1, [94, 93, 25], ⟨389, true, (53387/125000)⟩⟩, ⟨.polynomial 3, [112, 40, 48, 104, 75], ⟨24, true, (14561/50000)⟩⟩]
def state83 : List Endpoint := [⟨24, true, (14561/50000)⟩, ⟨389, true, (53387/125000)⟩, ⟨378, true, (159061/500000)⟩, ⟨138, true, (198497/500000)⟩, ⟨349, true, (57321/125000)⟩, ⟨289, true, (706787/1000000)⟩, ⟨269, true, (372691/1000000)⟩, ⟨249, true, (12889/25000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 4, [113, 5, 49, 52, 76], ⟨29, true, (157877/1000000)⟩⟩, ⟨.polynomial 72, [94, 34, 93, 36, 68], ⟨489, true, (152387/1000000)⟩⟩, ⟨.polynomial 103, [34, 37, 11, 5, 76], ⟨18, true, (76299/250000)⟩⟩, ⟨.polynomial 74, [107, 56, 106, 29, 69], ⟨468, true, (1789/15625)⟩⟩, ⟨.polynomial 90, [38, 90, 25, 106, 21], ⟨79, true, (20947/200000)⟩⟩, ⟨.polynomial 91, [16, 93, 24, 7, 23], ⟨137, true, (172637/1000000)⟩⟩, ⟨.polynomial 13, [115, 11, 49, 109, 91], ⟨689, true, (120591/500000)⟩⟩, ⟨.polynomial 92, [14, 93, 109, 37, 38], ⟨479, true, (9191/62500)⟩⟩]
def state84 : List Endpoint := [⟨479, true, (9191/62500)⟩, ⟨689, true, (120591/500000)⟩, ⟨137, true, (172637/1000000)⟩, ⟨79, true, (20947/200000)⟩, ⟨468, true, (1789/15625)⟩, ⟨18, true, (76299/250000)⟩, ⟨489, true, (152387/1000000)⟩, ⟨29, true, (157877/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨479, true, (9191/62500)⟩, ⟨689, true, (120591/500000)⟩, ⟨137, true, (172637/1000000)⟩, ⟨79, true, (20947/200000)⟩, ⟨468, true, (1789/15625)⟩, ⟨18, true, (76299/250000)⟩, ⟨489, true, (152387/1000000)⟩, ⟨29, true, (157877/1000000)⟩, ⟨24, true, (14561/50000)⟩, ⟨389, true, (53387/125000)⟩, ⟨378, true, (159061/500000)⟩, ⟨349, true, (57321/125000)⟩, ⟨289, true, (706787/1000000)⟩, ⟨269, true, (372691/1000000)⟩, ⟨15, true, (154781/500000)⟩, ⟨14, true, (75281/200000)⟩, ⟨39, true, (68407/125000)⟩, ⟨37, true, (349701/1000000)⟩, ⟨136, true, (27/200)⟩, ⟨578, true, (188299/1000000)⟩, ⟨457, true, (30377/250000)⟩, ⟨278, false, (115557/200000)⟩, ⟨17, true, (61781/500000)⟩, ⟨579, true, (62683/500000)⟩, ⟨67, true, (18897/100000)⟩, ⟨278, true, (107001/250000)⟩, ⟨247, true, (275539/1000000)⟩, ⟨146, true, (429159/1000000)⟩, ⟨13, true, (309549/1000000)⟩, ⟨148, true, (183727/500000)⟩, ⟨239, true, (392101/1000000)⟩, ⟨38, true, (208/625)⟩, ⟨34, true, (482519/1000000)⟩, ⟨28, true, (74877/200000)⟩, ⟨78, true, (15987/62500)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 27, 28, 29, 30, 32, 34, 40, 43, 50, 54, 55, 57, 59, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 107, [62, 33, 70, 31, 30, 34, 49], ⟨237, true, (206827/1000000)⟩⟩, ⟨.polynomial 94, [66, 34, 25, 76, 18, 72, 22], ⟨36, true, (29393/200000)⟩⟩, ⟨.polynomial 23, [82, 4, 22, 30, 81, 71, 44], ⟨47, true, (19987/125000)⟩⟩, ⟨.polynomial 78, [77, 21, 38, 40, 75, 69, 46], ⟨256, true, (138171/1000000)⟩⟩, ⟨.polynomial 24, [75, 20, 81, 34, 37, 67, 44], ⟨26, true, (188687/1000000)⟩⟩, ⟨.polynomial 79, [65, 14, 62, 16, 34, 67, 46], ⟨478, true, (90799/500000)⟩⟩, ⟨.polynomial 105, [87, 10, 11, 78, 39, 33, 51], ⟨46, true, (243081/1000000)⟩⟩, ⟨.polynomial 80, [40, 30, 19, 86, 14, 26, 56], ⟨257, true, (177347/1000000)⟩⟩]
def state85 : List Endpoint := [⟨257, true, (177347/1000000)⟩, ⟨46, true, (243081/1000000)⟩, ⟨478, true, (90799/500000)⟩, ⟨26, true, (188687/1000000)⟩, ⟨256, true, (138171/1000000)⟩, ⟨47, true, (19987/125000)⟩, ⟨36, true, (29393/200000)⟩, ⟨237, true, (206827/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 27, [41, 64, 20, 30, 15, 65, 57], ⟨127, true, (8521/50000)⟩⟩, ⟨.polynomial 83, [78, 86, 24, 73, 37, 13, 62], ⟨168, true, (169029/1000000)⟩⟩, ⟨.polynomial 97, [42, 67, 25, 20, 38, 4, 53], ⟨78, true, (25609/100000)⟩⟩, ⟨.polynomial 31, [82, 14, 88, 81, 44, 66, 49], ⟨789, true, (5637/31250)⟩⟩, ⟨.polynomial 34, [7, 89, 83], ⟨28, true, (374687/1000000)⟩⟩, ⟨.polynomial 34, [8, 67, 90], ⟨268, false, (99639/500000)⟩⟩, ⟨.polynomial 106, [12, 7, 82], ⟨34, true, (241523/500000)⟩⟩, ⟨.polynomial 84, [13, 92, 79], ⟨38, true, (66593/200000)⟩⟩]
def state86 : List Endpoint := [⟨38, true, (66593/200000)⟩, ⟨34, true, (241523/500000)⟩, ⟨268, false, (99639/500000)⟩, ⟨28, true, (374687/1000000)⟩, ⟨789, true, (5637/31250)⟩, ⟨78, true, (25609/100000)⟩, ⟨168, true, (169029/1000000)⟩, ⟨127, true, (8521/50000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 98, [33, 19, 78], ⟨39, true, (136859/250000)⟩⟩, ⟨.polynomial 35, [14, 39, 77], ⟨14, true, (188229/500000)⟩⟩, ⟨.polynomial 36, [15, 21, 18], ⟨49, true, (411687/1000000)⟩⟩, ⟨.polynomial 38, [8, 22, 7], ⟨89, true, (541209/1000000)⟩⟩, ⟨.polynomial 39, [19, 90, 82], ⟨239, true, (392827/1000000)⟩⟩, ⟨.polynomial 85, [93, 92, 25], ⟨248, true, (18781/62500)⟩⟩, ⟨.polynomial 40, [48, 92, 22], ⟨249, true, (103119/200000)⟩⟩, ⟨.polynomial 100, [15, 93, 46], ⟨259, true, (395713/1000000)⟩⟩]
def state87 : List Endpoint := [⟨259, true, (395713/1000000)⟩, ⟨249, true, (103119/200000)⟩, ⟨248, true, (18781/62500)⟩, ⟨239, true, (392827/1000000)⟩, ⟨89, true, (541209/1000000)⟩, ⟨49, true, (411687/1000000)⟩, ⟨14, true, (188229/500000)⟩, ⟨39, true, (136859/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 43, [95, 37, 25], ⟨289, true, (706873/1000000)⟩⟩, ⟨.polynomial 47, [85, 19, 82], ⟨148, true, (183799/500000)⟩⟩, ⟨.polynomial 50, [13, 47], ⟨27, true, (32613/200000)⟩⟩, ⟨.polynomial 54, [41], ⟨13, true, (154781/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [82, 99, 105, 23, 35, 72], ⟨269, false, (249169/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [83, 100, 106, 24, 10, 6, 35], ⟨469, true, (68189/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [84, 101, 107, 25, 19, 55], ⟨678, true, (132277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [85, 102, 108, 26, 11, 6], ⟨689, true, (241331/1000000)⟩⟩]
def state88 : List Endpoint := [⟨689, true, (241331/1000000)⟩, ⟨678, true, (132277/1000000)⟩, ⟨469, true, (68189/250000)⟩, ⟨269, false, (249169/500000)⟩, ⟨13, true, (154781/500000)⟩, ⟨27, true, (32613/200000)⟩, ⟨148, true, (183799/500000)⟩, ⟨289, true, (706873/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨689, true, (241331/1000000)⟩, ⟨678, true, (132277/1000000)⟩, ⟨469, true, (68189/250000)⟩, ⟨269, false, (249169/500000)⟩, ⟨13, true, (154781/500000)⟩, ⟨27, true, (32613/200000)⟩, ⟨148, true, (183799/500000)⟩, ⟨259, true, (395713/1000000)⟩, ⟨249, true, (103119/200000)⟩, ⟨248, true, (18781/62500)⟩, ⟨239, true, (392827/1000000)⟩, ⟨89, true, (541209/1000000)⟩, ⟨14, true, (188229/500000)⟩, ⟨39, true, (136859/250000)⟩, ⟨38, true, (66593/200000)⟩, ⟨34, true, (241523/500000)⟩, ⟨268, false, (99639/500000)⟩, ⟨28, true, (374687/1000000)⟩, ⟨789, true, (5637/31250)⟩, ⟨168, true, (169029/1000000)⟩, ⟨127, true, (8521/50000)⟩, ⟨26, true, (188687/1000000)⟩, ⟨256, true, (138171/1000000)⟩, ⟨47, true, (19987/125000)⟩, ⟨36, true, (29393/200000)⟩, ⟨479, true, (9191/62500)⟩, ⟨79, true, (20947/200000)⟩, ⟨24, true, (14561/50000)⟩, ⟨269, true, (372691/1000000)⟩, ⟨37, true, (349701/1000000)⟩, ⟨17, true, (61781/500000)⟩, ⟨579, true, (62683/500000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨126, false, (121463/250000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨234, false, (15384889413/25000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 27, 28, 29, 30, 32, 35, 40, 45, 49, 54, 55, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [48, 59, 71, 24, 12, 63, 6], ⟨146, true, (214631/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [48, 55, 31, 74, 28, 69, 68], ⟨247, true, (34449/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [48, 33, 28, 75, 23, 24, 30], ⟨267, true, (93407/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 65, 69, 73, 8, 32, 26], ⟨67, true, (94529/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 59, 24, 2, 11, 60, 57], ⟨579, true, (125409/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [47, 30, 69, 3, 80, 17, 77], ⟨17, true, (123569/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [9, 56, 70, 3, 23, 77, 51], ⟨78, false, (415953/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,6, true⟩, [10, 57, 71, 4, 10], ⟨267, false, (156169/500000)⟩⟩]
def state89 : List Endpoint := [⟨267, false, (156169/500000)⟩, ⟨78, false, (415953/1000000)⟩, ⟨17, true, (123569/1000000)⟩, ⟨579, true, (125409/1000000)⟩, ⟨67, true, (94529/500000)⟩, ⟨267, true, (93407/500000)⟩, ⟨247, true, (34449/125000)⟩, ⟨146, true, (214631/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [11, 58, 72, 5, 24, 48], ⟨278, false, (577681/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [12, 59, 73, 6, 77, 41, 65], ⟨457, true, (15189/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [13, 60, 74, 7, 18, 12], ⟨479, true, (73561/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [46, 29, 62, 63, 15, 25, 24], ⟨37, true, (69957/200000)⟩⟩, ⟨.polynomial 57, [0, 38, 69], ⟨39, true, (1711/3125)⟩⟩, ⟨.polynomial 58, [36, 7, 68], ⟨14, true, (75293/200000)⟩⟩, ⟨.polynomial 59, [87, 8, 68], ⟨15, true, (309569/1000000)⟩⟩, ⟨.polynomial 87, [13, 79, 4], ⟨249, true, (257857/500000)⟩⟩]
def state90 : List Endpoint := [⟨249, true, (257857/500000)⟩, ⟨15, true, (309569/1000000)⟩, ⟨14, true, (75293/200000)⟩, ⟨39, true, (1711/3125)⟩, ⟨37, true, (69957/200000)⟩, ⟨479, true, (73561/500000)⟩, ⟨457, true, (15189/125000)⟩, ⟨278, false, (577681/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 89, [13, 80, 66], ⟨269, true, (186407/500000)⟩⟩, ⟨.polynomial 102, [82, 0, 17], ⟨289, true, (141429/200000)⟩⟩, ⟨.polynomial 65, [80, 76, 20], ⟨349, true, (114689/250000)⟩⟩, ⟨.polynomial 67, [79, 78, 20], ⟨378, true, (318277/1000000)⟩⟩, ⟨.polynomial 1, [79, 78, 20], ⟨389, true, (427331/1000000)⟩⟩, ⟨.polynomial 3, [96, 30, 38, 88, 62], ⟨24, true, (291433/1000000)⟩⟩, ⟨.polynomial 74, [88, 41, 87, 21, 55], ⟨468, true, (57261/500000)⟩⟩, ⟨.polynomial 90, [28, 73, 19, 87, 15], ⟨79, true, (52423/500000)⟩⟩]
def state91 : List Endpoint := [⟨79, true, (52423/500000)⟩, ⟨468, true, (57261/500000)⟩, ⟨24, true, (291433/1000000)⟩, ⟨389, true, (427331/1000000)⟩, ⟨378, true, (318277/1000000)⟩, ⟨349, true, (114689/250000)⟩, ⟨289, true, (141429/200000)⟩, ⟨269, true, (186407/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨79, true, (52423/500000)⟩, ⟨468, true, (57261/500000)⟩, ⟨24, true, (291433/1000000)⟩, ⟨389, true, (427331/1000000)⟩, ⟨378, true, (318277/1000000)⟩, ⟨349, true, (114689/250000)⟩, ⟨289, true, (141429/200000)⟩, ⟨269, true, (186407/500000)⟩, ⟨249, true, (257857/500000)⟩, ⟨15, true, (309569/1000000)⟩, ⟨14, true, (75293/200000)⟩, ⟨39, true, (1711/3125)⟩, ⟨37, true, (69957/200000)⟩, ⟨457, true, (15189/125000)⟩, ⟨278, false, (577681/1000000)⟩, ⟨78, false, (415953/1000000)⟩, ⟨17, true, (123569/1000000)⟩, ⟨579, true, (125409/1000000)⟩, ⟨67, true, (94529/500000)⟩, ⟨469, true, (68189/250000)⟩, ⟨269, false, (249169/500000)⟩, ⟨13, true, (154781/500000)⟩, ⟨148, true, (183799/500000)⟩, ⟨239, true, (392827/1000000)⟩, ⟨89, true, (541209/1000000)⟩, ⟨34, true, (241523/500000)⟩, ⟨28, true, (374687/1000000)⟩, ⟨26, false, (58993/200000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 26, 27, 28, 30, 34, 35, 39, 41, 58, 60, 61, 62, 63, 66, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 91, [12, 37, 16, 4, 15], ⟨137, true, (172757/1000000)⟩⟩, ⟨.polynomial 13, [55, 7, 25, 50, 35], ⟨689, true, (241383/1000000)⟩⟩, ⟨.polynomial 92, [10, 37, 50, 21, 22], ⟨479, true, (18393/125000)⟩⟩, ⟨.polynomial 94, [47, 29, 21, 56, 15, 52, 17], ⟨36, true, (147067/1000000)⟩⟩, ⟨.polynomial 23, [61, 3, 17, 25, 60, 51, 34], ⟨47, true, (19991/125000)⟩⟩, ⟨.polynomial 24, [54, 16, 59, 28, 31, 47, 33], ⟨26, true, (188873/1000000)⟩⟩, ⟨.polynomial 79, [46, 9, 43, 11, 28, 47, 35], ⟨478, true, (2271/12500)⟩⟩, ⟨.polynomial 97, [32, 44, 17, 11, 28, 0, 38], ⟨78, true, (256269/1000000)⟩⟩]
def state92 : List Endpoint := [⟨78, true, (256269/1000000)⟩, ⟨478, true, (2271/12500)⟩, ⟨26, true, (188873/1000000)⟩, ⟨47, true, (19991/125000)⟩, ⟨36, true, (147067/1000000)⟩, ⟨479, true, (18393/125000)⟩, ⟨689, true, (241383/1000000)⟩, ⟨137, true, (172757/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 31, [57, 8, 62, 56, 34, 43, 35], ⟨789, true, (90257/500000)⟩⟩, ⟨.polynomial 34, [3, 63, 58], ⟨28, true, (374873/1000000)⟩⟩, ⟨.polynomial 84, [6, 64, 53], ⟨38, true, (333067/1000000)⟩⟩, ⟨.polynomial 98, [23, 11, 52], ⟨39, true, (547631/1000000)⟩⟩, ⟨.polynomial 35, [7, 28, 52], ⟨14, true, (376497/1000000)⟩⟩, ⟨.polynomial 99, [69, 13, 30], ⟨59, true, (64651/200000)⟩⟩, ⟨.polynomial 37, [32, 14, 49], ⟨69, true, (48363/125000)⟩⟩, ⟨.polynomial 38, [7, 15, 6], ⟨89, true, (541629/1000000)⟩⟩]
def state93 : List Endpoint := [⟨89, true, (541629/1000000)⟩, ⟨69, true, (48363/125000)⟩, ⟨59, true, (64651/200000)⟩, ⟨14, true, (376497/1000000)⟩, ⟨39, true, (547631/1000000)⟩, ⟨38, true, (333067/1000000)⟩, ⟨28, true, (374873/1000000)⟩, ⟨789, true, (90257/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨89, true, (541629/1000000)⟩, ⟨69, true, (48363/125000)⟩, ⟨59, true, (64651/200000)⟩, ⟨14, true, (376497/1000000)⟩, ⟨39, true, (547631/1000000)⟩, ⟨38, true, (333067/1000000)⟩, ⟨28, true, (374873/1000000)⟩, ⟨789, true, (90257/500000)⟩, ⟨478, true, (2271/12500)⟩, ⟨479, true, (18393/125000)⟩, ⟨689, true, (241383/1000000)⟩, ⟨468, true, (57261/500000)⟩, ⟨24, true, (291433/1000000)⟩, ⟨269, true, (186407/500000)⟩, ⟨15, true, (309569/1000000)⟩, ⟨17, true, (123569/1000000)⟩, ⟨249, false, (862359/1000000)⟩, ⟨15, false, (57857617413/100000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 14, 17, 18, 23, 25, 32, 48, 49, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 74] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 85, [30, 29, 11], ⟨248, true, (150261/500000)⟩⟩, ⟨.polynomial 43, [30, 14, 11], ⟨289, true, (707197/1000000)⟩⟩, ⟨.polynomial 47, [24, 10, 21], ⟨148, true, (1149/3125)⟩⟩, ⟨.polynomial 48, [22, 21, 10], ⟨189, true, (183257/500000)⟩⟩, ⟨.polynomial 54, [18], ⟨13, true, (309569/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [22, 26, 20, 40, 17, 37, 36], ⟨247, true, (137813/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [22, 15, 34, 0, 42, 9, 40], ⟨17, true, (123573/1000000)⟩⟩]
def state94 : List Endpoint := [⟨17, true, (123573/1000000)⟩, ⟨247, true, (137813/500000)⟩, ⟨13, true, (309569/1000000)⟩, ⟨189, true, (183257/500000)⟩, ⟨148, true, (1149/3125)⟩, ⟨289, true, (707197/1000000)⟩, ⟨248, true, (150261/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-374873/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-333067/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-547631/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-309569/1000000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-541629/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[0]), ((-376497/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-64651/200000),[])]
def factor8 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-150261/500000),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-707197/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-1149/3125),[])]
def factor13 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-183257/500000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-57261/500000),[])]
def factor16 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-123573/1000000),[])]
def factor18 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-48363/125000),[])]
def factor24 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-186407/500000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor33 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state94, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (374873/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((374873/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (333067/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((333067/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (547631/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((547631/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (309569/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((309569/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (541629/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((541629/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (376497/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((376497/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (64651/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((64651/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (150261/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((150261/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (707197/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((707197/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (1149/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((1149/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (183257/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((183257/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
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
  · have he := hb (⟨468, true, (57261/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((57261/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (123573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((123573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (48363/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((48363/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (186407/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((186407/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation32.terms (by simpa [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((59787/200000),(215457/500000)), ((42279/250000),(16237/40000)), ((135383/200000),(833901/1000000)), ((639219/1000000),(833901/1000000)), ((135383/200000),(833901/1000000)), ((84429/125000),(848851/1000000)), ((279137/500000),(395769/500000)), ((45547/200000),(373823/1000000)), ((128957/500000),(411407/1000000)), ((62201/100000),(753413/1000000)), ((11071/12500),1), ((5587/20000),(237137/500000)), ((42279/250000),(94541/250000)), ((446081/500000),1)]

def box0 : Box := [((16581/62500),(56857/125000)), ((153639/1000000),(220163/500000)), ((115969/200000),(171261/200000)), ((564417/1000000),(171261/200000)), ((115969/200000),(171261/200000)), ((641793/1000000),(54413/62500)), ((464573/1000000),(408511/500000)), ((174269/1000000),(205249/500000)), ((79761/500000),(503321/1000000)), ((113719/250000),(775779/1000000)), ((78951/100000),1), ((122409/500000),(514149/1000000)), ((137641/1000000),(208163/500000)), ((398587/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(16581/62500)⟩, ⟨1,1,true,(153639/1000000)⟩, ⟨2,11,true,(122409/500000)⟩, ⟨3,13,true,(757301/1000000)⟩, ⟨4,5,true,(626813/1000000)⟩, ⟨5,13,true,(398587/500000)⟩, ⟨6,5,true,(641793/1000000)⟩, ⟨7,12,false,(208163/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmppmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((16581/62500),(56857/125000)), ((153639/1000000),(216327/500000)), ((115969/200000),(105989/125000)), ((599893/1000000),(171261/200000)), ((115969/200000),(171261/200000)), ((641793/1000000),(54413/62500)), ((464573/1000000),(408511/500000)), ((174269/1000000),(205249/500000)), ((79761/500000),(503321/1000000)), ((113719/250000),(775779/1000000)), ((215209/250000),1), ((122409/500000),(61327/125000)), ((153639/1000000),(208163/500000)), ((835573/1000000),1)]
def cutGroup1 : List Cut := [⟨8,12,true,(153639/1000000)⟩, ⟨9,3,true,(599893/1000000)⟩, ⟨9,11,false,(50123/100000)⟩, ⟨10,1,false,(216327/500000)⟩, ⟨10,10,true,(215209/250000)⟩, ⟨10,13,true,(835573/1000000)⟩, ⟨11,2,false,(105989/125000)⟩, ⟨12,11,false,(61327/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((16581/62500),(56857/125000)), ((153639/1000000),(216327/500000)), ((115969/200000),(105989/125000)), ((599893/1000000),(171261/200000)), ((115969/200000),(171261/200000)), ((641793/1000000),(867647/1000000)), ((464573/1000000),(162443/200000)), ((174269/1000000),(205249/500000)), ((205151/1000000),(232181/500000)), ((3437/6250),(772321/1000000)), ((215209/250000),1), ((122409/500000),(61327/125000)), ((153639/1000000),(208163/500000)), ((168607/200000),1)]
def cutGroup2 : List Cut := [⟨13,13,true,(168607/200000)⟩, ⟨14,5,false,(867647/1000000)⟩, ⟨15,6,false,(203179/250000)⟩, ⟨16,6,false,(162443/200000)⟩, ⟨17,8,true,(205151/1000000)⟩, ⟨18,9,false,(772321/1000000)⟩, ⟨19,8,false,(232181/500000)⟩, ⟨19,9,true,(3437/6250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((16581/62500),(56857/125000)), ((153639/1000000),(216327/500000)), ((115969/200000),(105989/125000)), ((599893/1000000),(171261/200000)), ((115969/200000),(105989/125000)), ((641793/1000000),(866047/1000000)), ((526453/1000000),(162443/200000)), ((88847/500000),(390901/1000000)), ((246639/1000000),(232181/500000)), ((3437/6250),(772321/1000000)), ((215209/250000),1), ((122409/500000),(61327/125000)), ((77403/500000),(208163/500000)), ((168607/200000),1)]
def cutGroup3 : List Cut := [⟨20,7,false,(390901/1000000)⟩, ⟨21,7,true,(88847/500000)⟩, ⟨22,8,true,(246639/1000000)⟩, ⟨23,6,true,(476971/1000000)⟩, ⟨24,6,true,(526453/1000000)⟩, ⟨25,4,false,(105989/125000)⟩, ⟨26,5,false,(866047/1000000)⟩, ⟨27,12,true,(77403/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((288779/1000000),(55751/125000)), ((77403/500000),(53319/125000)), ((127871/200000),(105989/125000)), ((599893/1000000),(105989/125000)), ((127871/200000),(105989/125000)), ((641793/1000000),(866047/1000000)), ((526453/1000000),(162443/200000)), ((88847/500000),(390901/1000000)), ((246639/1000000),(232181/500000)), ((3437/6250),(772321/1000000)), ((215209/250000),1), ((122409/500000),(61327/125000)), ((77403/500000),(208163/500000)), ((168607/200000),1)]
def cutGroup4 : List Cut := [⟨28,1,true,(77403/500000)⟩, ⟨29,3,false,(105989/125000)⟩, ⟨29,4,true,(599893/1000000)⟩, ⟨30,0,false,(55751/125000)⟩, ⟨30,4,true,(127871/200000)⟩, ⟨31,1,false,(53319/125000)⟩, ⟨32,2,true,(127871/200000)⟩, ⟨0,0,true,(288779/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((288779/1000000),(55751/125000)), ((161103/1000000),(53319/125000)), ((127871/200000),(105989/125000)), ((627593/1000000),(105989/125000)), ((127871/200000),(105989/125000)), ((166319/250000),(866047/1000000)), ((526453/1000000),(162443/200000)), ((88847/500000),(390901/1000000)), ((246639/1000000),(232181/500000)), ((3437/6250),(772321/1000000)), ((215209/250000),1), ((269359/1000000),(244839/500000)), ((161103/1000000),(78681/200000)), ((168607/200000),1)]
def cutGroup5 : List Cut := [⟨1,1,true,(161103/1000000)⟩, ⟨2,11,true,(269359/1000000)⟩, ⟨4,5,true,(326937/500000)⟩, ⟨6,5,true,(166319/250000)⟩, ⟨7,12,false,(78681/200000)⟩, ⟨8,12,true,(161103/1000000)⟩, ⟨9,3,true,(627593/1000000)⟩, ⟨9,11,false,(244839/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((288779/1000000),(55751/125000)), ((161103/1000000),(52397/125000)), ((127871/200000),(167851/200000)), ((627593/1000000),(105989/125000)), ((127871/200000),(105989/125000)), ((166319/250000),(54037/62500)), ((105863/200000),(160411/200000)), ((88847/500000),(390901/1000000)), ((246639/1000000),(232181/500000)), ((3437/6250),(772321/1000000)), ((8683/10000),1), ((269359/1000000),(482621/1000000)), ((161103/1000000),(78681/200000)), ((438017/500000),1)]
def cutGroup6 : List Cut := [⟨10,1,false,(52397/125000)⟩, ⟨10,10,true,(8683/10000)⟩, ⟨11,2,false,(167851/200000)⟩, ⟨12,11,false,(482621/1000000)⟩, ⟨13,13,true,(438017/500000)⟩, ⟨14,5,false,(54037/62500)⟩, ⟨15,6,false,(160411/200000)⟩, ⟨33,6,true,(105863/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((288779/1000000),(55751/125000)), ((161103/1000000),(52397/125000)), ((127871/200000),(167851/200000)), ((627593/1000000),(105989/125000)), ((127871/200000),(105989/125000)), ((166319/250000),(54037/62500)), ((268383/500000),(160411/200000)), ((105597/500000),(191187/500000)), ((254103/1000000),(219971/500000)), ((302669/500000),(767479/1000000)), ((8683/10000),1), ((269359/1000000),(482621/1000000)), ((161103/1000000),(78681/200000)), ((438017/500000),1)]
def cutGroup7 : List Cut := [⟨18,9,false,(767479/1000000)⟩, ⟨19,8,false,(219971/500000)⟩, ⟨19,9,true,(302669/500000)⟩, ⟨20,7,false,(191187/500000)⟩, ⟨21,7,true,(105597/500000)⟩, ⟨22,8,true,(254103/1000000)⟩, ⟨24,6,true,(533917/1000000)⟩, ⟨34,6,true,(268383/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((288779/1000000),(438531/1000000)), ((161997/1000000),(413411/1000000)), ((127871/200000),(167851/200000)), ((627593/1000000),(167851/200000)), ((41409/62500),(167851/200000)), ((166319/250000),(862863/1000000)), ((268383/500000),(160411/200000)), ((105597/500000),(191187/500000)), ((254103/1000000),(219971/500000)), ((302669/500000),(767479/1000000)), ((8683/10000),1), ((269359/1000000),(482621/1000000)), ((161997/1000000),(78681/200000)), ((438017/500000),1)]
def cutGroup8 : List Cut := [⟨25,4,false,(167851/200000)⟩, ⟨26,5,false,(862863/1000000)⟩, ⟨27,12,true,(161997/1000000)⟩, ⟨28,1,true,(161997/1000000)⟩, ⟨29,3,false,(167851/200000)⟩, ⟨30,0,false,(438531/1000000)⟩, ⟨30,4,true,(41409/62500)⟩, ⟨31,1,false,(413411/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((59787/200000),(438531/1000000)), ((82457/500000),(413411/1000000)), ((41409/62500),(167851/200000)), ((627593/1000000),(167851/200000)), ((41409/62500),(167851/200000)), ((84429/125000),(862863/1000000)), ((268383/500000),(160411/200000)), ((105597/500000),(191187/500000)), ((254103/1000000),(219971/500000)), ((302669/500000),(767479/1000000)), ((8683/10000),1), ((5587/20000),(482621/1000000)), ((82457/500000),(94541/250000)), ((438017/500000),1)]
def cutGroup9 : List Cut := [⟨32,2,true,(41409/62500)⟩, ⟨0,0,true,(59787/200000)⟩, ⟨1,1,true,(82457/500000)⟩, ⟨2,11,true,(5587/20000)⟩, ⟨4,5,true,(166949/250000)⟩, ⟨6,5,true,(84429/125000)⟩, ⟨7,12,false,(94541/250000)⟩, ⟨8,12,true,(82457/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((59787/200000),(438531/1000000)), ((82457/500000),(82113/200000)), ((41409/62500),(833901/1000000)), ((639219/1000000),(167851/200000)), ((41409/62500),(167851/200000)), ((84429/125000),(848851/1000000)), ((268383/500000),(160411/200000)), ((105597/500000),(191187/500000)), ((254103/1000000),(219971/500000)), ((302669/500000),(767479/1000000)), ((11071/12500),1), ((5587/20000),(237137/500000)), ((82457/500000),(94541/250000)), ((438017/500000),1)]
def cutGroup10 : List Cut := [⟨9,3,true,(639219/1000000)⟩, ⟨9,11,false,(239693/500000)⟩, ⟨10,1,false,(82113/200000)⟩, ⟨10,10,true,(872111/1000000)⟩, ⟨11,2,false,(833901/1000000)⟩, ⟨11,10,true,(11071/12500)⟩, ⟨12,11,false,(237137/500000)⟩, ⟨13,5,false,(848851/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((59787/200000),(438531/1000000)), ((82457/500000),(82113/200000)), ((41409/62500),(833901/1000000)), ((639219/1000000),(167851/200000)), ((41409/62500),(167851/200000)), ((84429/125000),(848851/1000000)), ((558177/1000000),(395769/500000)), ((45547/200000),(373823/1000000)), ((254103/1000000),(411407/1000000)), ((62201/100000),(753413/1000000)), ((11071/12500),1), ((5587/20000),(237137/500000)), ((82457/500000),(94541/250000)), ((446081/500000),1)]
def cutGroup11 : List Cut := [⟨13,13,true,(446081/500000)⟩, ⟨35,6,false,(395769/500000)⟩, ⟨33,6,true,(558177/1000000)⟩, ⟨18,9,false,(753413/1000000)⟩, ⟨19,8,false,(411407/1000000)⟩, ⟨19,9,true,(62201/100000)⟩, ⟨20,7,false,(373823/1000000)⟩, ⟨21,7,true,(45547/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((59787/200000),(215457/500000)), ((42279/250000),(82113/200000)), ((41409/62500),(833901/1000000)), ((639219/1000000),(833901/1000000)), ((135383/200000),(833901/1000000)), ((84429/125000),(848851/1000000)), ((279137/500000),(395769/500000)), ((45547/200000),(373823/1000000)), ((128957/500000),(411407/1000000)), ((62201/100000),(753413/1000000)), ((11071/12500),1), ((5587/20000),(237137/500000)), ((42279/250000),(94541/250000)), ((446081/500000),1)]
def cutGroup12 : List Cut := [⟨22,8,true,(128957/500000)⟩, ⟨34,6,true,(279137/500000)⟩, ⟨25,4,false,(833901/1000000)⟩, ⟨27,12,true,(42279/250000)⟩, ⟨28,1,true,(42279/250000)⟩, ⟨29,3,false,(833901/1000000)⟩, ⟨30,0,false,(215457/500000)⟩, ⟨30,4,true,(135383/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨31,1,false,(16237/40000)⟩, ⟨32,2,true,(135383/200000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state94, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR hBQS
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
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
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
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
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
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  exact coordinate_bounds p hbox hs hstate94


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) true] ++ base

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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-71136911157/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-60123625559/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-25304327291/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-66789441877/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-946320611/6250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-314771449649/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((954784031/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-7356505599/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-195344719643/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-126850123889/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-142242139873/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-147906218741/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-66377/250000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-108880895361/500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-53998511703/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-9624155291/200000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-191063193863/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((11596223749/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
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

def seeds : List Endpoint := [⟨189, false, (59293994181/125000000000)⟩, ⟨179, false, (600514939/3906250000)⟩, ⟨158, false, (327430587941/500000000000)⟩, ⟨479, false, (149658292079/500000000000)⟩, ⟨148, false, (139065021/250000000)⟩, ⟨389, false, (281960431463/500000000000)⟩, ⟨139, false, (65760205827/125000000000)⟩, ⟨359, false, (132957/200000)⟩, ⟨357, false, (575987/1000000)⟩, ⟨135, false, (833901/1000000)⟩, ⟨349, false, (746539093899/1000000000000)⟩, ⟨134, false, (3354924483/4000000000)⟩, ⟨289, false, (207721/250000)⟩, ⟨129, false, (48396791531/125000000000)⟩, ⟨127, false, (333083150549/1000000000000)⟩, ⟨259, false, (132957/200000)⟩, ⟨258, false, (13780606987/20000000000)⟩, ⟨125, false, (96151606947/125000000000)⟩, ⟨249, false, (207721/250000)⟩, ⟨239, false, (132957/200000)⟩, ⟨89, false, (35423567097/50000000000)⟩, ⟨59, false, (18642299841/40000000000)⟩, ⟨15, false, (114643875579/250000000000)⟩, ⟨14, false, (137479/250000)⟩, ⟨29, false, (79525253093/200000000000)⟩, ⟨28, false, (112128727/250000000)⟩, ⟨24, false, (23779859919/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (78530584113/500000000000)⟩, ⟨578, true, (191063193863/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (74304282547/500000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (111133685019/1000000000000)⟩, ⟨145, true, (645075517/4000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (135383/200000)⟩, ⟨349, true, (439502965441/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (185339929551/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (166099/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (43743702791/100000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨249, true, (547756498809/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26429289519/40000000000)⟩, ⟨245, true, (29648173203/125000000000)⟩, ⟨237, true, (1685584899/10000000000)⟩, ⟨89, true, (122537793/312500000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (60704248239/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (1462094191/3125000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (164468591861/500000000000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (233034737713/1000000000000)⟩, ⟨37, true, (60123625559/250000000000)⟩, ⟨13, true, (16551790197/100000000000)⟩, ⟨35, true, (135383/200000)⟩, ⟨34, true, (26463917193/50000000000)⟩, ⟨29, true, (18859858599/125000000000)⟩, ⟨26, true, (13798577819/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (64182978813/200000000000)⟩, ⟨24, true, (22280154309/62500000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (59293994181/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((59293994181/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,9) true (600514939/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((600514939/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (327430587941/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((327430587941/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,9) false (149658292079/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 false
              [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12])] ((149658292079/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (139065021/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((139065021/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (281960431463/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((281960431463/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (65760205827/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((65760205827/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (132957/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((132957/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (575987/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((575987/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (833901/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((833901/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (746539093899/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((746539093899/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (3354924483/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((3354924483/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (207721/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((207721/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (48396791531/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((48396791531/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (333083150549/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((333083150549/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (132957/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((132957/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (13780606987/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((13780606987/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (96151606947/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((96151606947/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (207721/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((207721/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (132957/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((132957/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (35423567097/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((35423567097/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (18642299841/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((18642299841/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (114643875579/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((114643875579/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (137479/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((137479/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (79525253093/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((79525253093/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (112128727/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((112128727/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (23779859919/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((23779859919/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,8,9) false (78530584113/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-78530584113/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,7,8) true (191063193863/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
              [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-191063193863/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,7) false (74304282547/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 7 true
              [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8])] ((-74304282547/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (111133685019/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-111133685019/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (645075517/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-645075517/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (135383/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-135383/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (439502965441/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-439502965441/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (185339929551/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-185339929551/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (166099/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-166099/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (43743702791/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-43743702791/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (547756498809/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-547756498809/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (26429289519/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-26429289519/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (29648173203/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-29648173203/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,7) true (1685584899/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-1685584899/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (122537793/312500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-122537793/312500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,7) true (60704248239/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 7 false
              [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8])] ((-60704248239/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (1462094191/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-1462094191/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (164468591861/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-164468591861/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (233034737713/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-233034737713/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (60123625559/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-60123625559/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (16551790197/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-16551790197/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (135383/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-135383/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (26463917193/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-26463917193/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (18859858599/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-18859858599/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (13798577819/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-13798577819/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (64182978813/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-64182978813/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (22280154309/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-22280154309/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,5,6,7,9⟩
def clause : Clause := [[(-1,[56, 79]), (-1,[57, 69]), (1,[59, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,8,9⟩
def clause : Clause := [[(-1,[245, 289]), (-1,[248, 259]), (1,[249, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,6,9⟩
def clause : Clause := [[(-1,[34, 369]), (1,[36, 349]), (-1,[39, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,4,5⟩
def clause : Clause := [[(-1,[28, 458]), (1,[48, 258]), (-1,[58, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,4,6⟩
def clause : Clause := [[(1,[28, 468]), (-1,[48, 268]), (-1,[68, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [[(1,[267, 59]), (-1,[679, 25]), (-1,[279, 56]), (-1,[269, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [[(-1,[45, 127]), (-1,[457, 12]), (-1,[57, 124]), (1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (-1,[578, 29]), (1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 7 0 2 6 8
def clause : Clause := [[(1,[26, 378]), (-1,[268, 37]), (-1,[68, 237]), (-1,[28, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 5 0 2 6 8
def clause : Clause := [[(-1,[26, 458]), (-1,[268, 45]), (-1,[68, 245]), (1,[28, 456])]]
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
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 7 0 2 4 8
def clause : Clause := [[(-1,[24, 178]), (-1,[248, 17]), (1,[48, 127]), (-1,[28, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 7 0 2 6 8
def clause : Clause := [[(-1,[26, 178]), (-1,[268, 17]), (-1,[68, 127]), (1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 2 6 8
def clause : Clause := [[(1,[26, 789]), (-1,[268, 79]), (-1,[68, 279]), (-1,[28, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (-1,[456, 279]), (1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (6,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨0,2,5,7,8⟩
def clause : Clause := [[(1,[25, 78]), (-1,[27, 58]), (-1,[28, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(-1,[27, 578]), (-1,[57, 278]), (1,[78, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (-1,[17, 378]), (1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (-1,[137, 45]), (1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 7 4 5 8 9
def clause : Clause := [[(-1,[458, 279]), (1,[589, 247]), (-1,[489, 257]), (-1,[459, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,4,1)
def clause : Clause := [[(1,[34]), (1,[14]), (-1,[13]), (-1,[134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by simpa [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 68, 57], ⟨28, true, (64797/200000)⟩⟩, ⟨.polynomial 0, [26, 69, 58], ⟨26, false, (52503/200000)⟩⟩, ⟨.polynomial 1, [80, 69, 43], ⟨39, true, (213247/500000)⟩⟩, ⟨.polynomial 2, [72, 70, 30], ⟨69, true, (19213/62500)⟩⟩, ⟨.polynomial 3, [69, 59, 45], ⟨239, true, (177279/500000)⟩⟩, ⟨.polynomial 4, [10, 49, 48], ⟨689, false, (377921/1000000)⟩⟩, ⟨.polynomial 5, [42, 41, 36], ⟨146, true, (20913/62500)⟩⟩, ⟨.polynomial 6, [11, 43, 36], ⟨478, false, (370261/1000000)⟩⟩]
def state0 : List Endpoint := [⟨478, false, (370261/1000000)⟩, ⟨146, true, (20913/62500)⟩, ⟨689, false, (377921/1000000)⟩, ⟨239, true, (177279/500000)⟩, ⟨69, true, (19213/62500)⟩, ⟨39, true, (213247/500000)⟩, ⟨26, false, (52503/200000)⟩, ⟨28, true, (64797/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [8, 37, 36], ⟨789, false, (9011/31250)⟩⟩, ⟨.polynomial 8, [84, 76, 83, 5, 30], ⟨67, true, (6349/50000)⟩⟩, ⟨.polynomial 9, [74, 64, 71, 69, 28], ⟨258, true, (145897/500000)⟩⟩, ⟨.polynomial 10, [92, 54, 8, 62, 21], ⟨36, true, (23813/200000)⟩⟩, ⟨.polynomial 11, [75, 41, 70, 48, 16], ⟨127, true, (459/2500)⟩⟩, ⟨.polynomial 11, [76, 42, 71, 49, 27], ⟨148, true, (306619/1000000)⟩⟩, ⟨.polynomial 12, [66, 47, 60, 54, 23], ⟨149, true, (131353/1000000)⟩⟩, ⟨.polynomial 13, [83, 71, 11, 72, 9], ⟨26, true, (28861/200000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (28861/200000)⟩, ⟨149, true, (131353/1000000)⟩, ⟨148, true, (306619/1000000)⟩, ⟨127, true, (459/2500)⟩, ⟨36, true, (23813/200000)⟩, ⟨258, true, (145897/500000)⟩, ⟨67, true, (6349/50000)⟩, ⟨789, false, (9011/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [66, 45, 58, 52, 8], ⟨137, true, (81591/500000)⟩⟩, ⟨.polynomial 15, [16, 55, 90, 78, 33], ⟨48, true, (233177/1000000)⟩⟩, ⟨.polynomial 16, [0, 75, 86, 79, 43], ⟨468, true, (531/5000)⟩⟩, ⟨.polynomial 17, [92, 76, 87, 8, 44], ⟨568, true, (157517/1000000)⟩⟩, ⟨.polynomial 18, [88, 74, 86, 77, 45], ⟨689, true, (28151/125000)⟩⟩, ⟨.polynomial 19, [82, 52, 75, 59, 37], ⟨489, true, (157267/1000000)⟩⟩, ⟨.polynomial 20, [82, 63, 77, 70, 41], ⟨479, true, (2158/15625)⟩⟩, ⟨.polynomial 21, [78, 2, 77, 50, 14], ⟨269, true, (59293/200000)⟩⟩]
def state2 : List Endpoint := [⟨269, true, (59293/200000)⟩, ⟨479, true, (2158/15625)⟩, ⟨489, true, (157267/1000000)⟩, ⟨689, true, (28151/125000)⟩, ⟨568, true, (157517/1000000)⟩, ⟨468, true, (531/5000)⟩, ⟨48, true, (233177/1000000)⟩, ⟨137, true, (81591/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [65, 109, 79, 104, 19, 98, 45], ⟨237, true, (269863/1000000)⟩⟩, ⟨.polynomial 23, [52, 110, 80, 100, 1, 99, 46], ⟨267, true, (188833/1000000)⟩⟩, ⟨.polynomial 24, [62, 99, 55, 103, 12, 100, 48], ⟨478, true, (204327/1000000)⟩⟩, ⟨.polynomial 25, [88, 23, 5, 11, 87, 95, 39], ⟨46, true, (95923/500000)⟩⟩, ⟨.polynomial 26, [105, 15, 67, 112, 102, 91, 45], ⟨47, true, (74471/500000)⟩⟩, ⟨.polynomial 27, [103, 83, 61, 111, 102, 84, 44], ⟨78, true, (205903/1000000)⟩⟩, ⟨.polynomial 28, [87, 108, 98, 5, 29, 75, 28], ⟨378, true, (147789/500000)⟩⟩, ⟨.polynomial 29, [88, 28, 99, 26, 30, 74, 36], ⟨26, true, (182239/1000000)⟩⟩]
def state3 : List Endpoint := [⟨26, true, (182239/1000000)⟩, ⟨378, true, (147789/500000)⟩, ⟨78, true, (205903/1000000)⟩, ⟨47, true, (74471/500000)⟩, ⟨46, true, (95923/500000)⟩, ⟨478, true, (204327/1000000)⟩, ⟨267, true, (188833/1000000)⟩, ⟨237, true, (269863/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨26, true, (182239/1000000)⟩, ⟨378, true, (147789/500000)⟩, ⟨78, true, (205903/1000000)⟩, ⟨47, true, (74471/500000)⟩, ⟨46, true, (95923/500000)⟩, ⟨478, true, (204327/1000000)⟩, ⟨267, true, (188833/1000000)⟩, ⟨237, true, (269863/1000000)⟩, ⟨479, true, (2158/15625)⟩, ⟨689, true, (28151/125000)⟩, ⟨568, true, (157517/1000000)⟩, ⟨468, true, (531/5000)⟩, ⟨137, true, (81591/500000)⟩, ⟨149, true, (131353/1000000)⟩, ⟨148, true, (306619/1000000)⟩, ⟨127, true, (459/2500)⟩, ⟨36, true, (23813/200000)⟩, ⟨67, true, (6349/50000)⟩, ⟨146, true, (20913/62500)⟩, ⟨26, false, (52503/200000)⟩, ⟨28, true, (64797/200000)⟩, ⟨189, false, (59293994181/125000000000)⟩, ⟨179, false, (600514939/3906250000)⟩, ⟨158, false, (327430587941/500000000000)⟩, ⟨479, false, (149658292079/500000000000)⟩, ⟨148, false, (139065021/250000000)⟩, ⟨139, false, (65760205827/125000000000)⟩, ⟨359, false, (132957/200000)⟩, ⟨357, false, (575987/1000000)⟩, ⟨135, false, (833901/1000000)⟩, ⟨134, false, (3354924483/4000000000)⟩, ⟨289, false, (207721/250000)⟩, ⟨129, false, (48396791531/125000000000)⟩, ⟨127, false, (333083150549/1000000000000)⟩, ⟨249, false, (207721/250000)⟩, ⟨89, false, (35423567097/50000000000)⟩, ⟨59, false, (18642299841/40000000000)⟩, ⟨15, false, (114643875579/250000000000)⟩, ⟨14, false, (137479/250000)⟩, ⟨29, false, (79525253093/200000000000)⟩, ⟨28, false, (112128727/250000000)⟩, ⟨24, false, (23779859919/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (78530584113/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (645075517/4000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (135383/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (185339929551/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (166099/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (547756498809/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26429289519/40000000000)⟩, ⟨245, true, (29648173203/125000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (1462094191/3125000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (164468591861/500000000000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (233034737713/1000000000000)⟩, ⟨37, true, (60123625559/250000000000)⟩, ⟨13, true, (16551790197/100000000000)⟩, ⟨35, true, (135383/200000)⟩, ⟨34, true, (26463917193/50000000000)⟩, ⟨29, true, (18859858599/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (22280154309/62500000000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 17, 18, 19, 20, 22, 25, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 68, 69, 70, 72, 73, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 89, 92, 93, 94, 95, 96, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [0, 50, 64, 79, 71, 69, 40], ⟨456, true, (16911/125000)⟩⟩, ⟨.polynomial 31, [83, 49, 77, 61, 81, 52, 29], ⟨14, true, (57737/200000)⟩⟩, ⟨.polynomial 32, [79, 50, 19, 53, 78, 20, 40], ⟨567, true, (74727/500000)⟩⟩, ⟨.polynomial 33, [79, 17, 5, 54, 78, 51, 41], ⟨578, true, (95681/500000)⟩⟩, ⟨.polynomial 34, [80, 17, 74, 55, 78, 52, 42], ⟨579, true, (9667/100000)⟩⟩, ⟨.polynomial 35, [91, 49, 71, 78, 25, 53, 38], ⟨48, true, (66973/250000)⟩⟩, ⟨.polynomial 36, [6, 50, 70, 79, 77, 21, 46], ⟨167, true, (4757/50000)⟩⟩, ⟨.polynomial 37, [89, 0, 85, 62, 88, 4, 36], ⟨67, true, (138009/1000000)⟩⟩]
def state4 : List Endpoint := [⟨67, true, (138009/1000000)⟩, ⟨167, true, (4757/50000)⟩, ⟨48, true, (66973/250000)⟩, ⟨579, true, (9667/100000)⟩, ⟨578, true, (95681/500000)⟩, ⟨567, true, (74727/500000)⟩, ⟨14, true, (57737/200000)⟩, ⟨456, true, (16911/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [76, 79, 6, 72, 93, 19, 49], ⟨168, true, (33027/200000)⟩⟩, ⟨.polynomial 39, [91, 53, 87, 10, 90, 5, 38], ⟨78, true, (212367/1000000)⟩⟩, ⟨.polynomial 40, [74, 80, 81, 73, 30, 52, 29], ⟨789, true, (18067/100000)⟩⟩, ⟨.polynomial 41, [80, 53, 10, 74, 78, 6, 35], ⟨256, true, (72883/500000)⟩⟩, ⟨.polynomial 42, [12, 83, 76], ⟨28, true, (368239/1000000)⟩⟩, ⟨.polynomial 42, [13, 53, 84], ⟨268, false, (43319/250000)⟩⟩, ⟨.polynomial 43, [30, 85, 68], ⟨38, true, (61013/200000)⟩⟩, ⟨.polynomial 44, [18, 88, 63], ⟨14, true, (167471/500000)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (167471/500000)⟩, ⟨38, true, (61013/200000)⟩, ⟨268, false, (43319/250000)⟩, ⟨28, true, (368239/1000000)⟩, ⟨256, true, (72883/500000)⟩, ⟨789, true, (18067/100000)⟩, ⟨78, true, (212367/1000000)⟩, ⟨168, true, (33027/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [19, 86, 24], ⟨49, true, (190027/500000)⟩⟩, ⟨.polynomial 46, [93, 87, 12], ⟨59, true, (28267/100000)⟩⟩, ⟨.polynomial 47, [10, 88, 60], ⟨69, true, (324009/1000000)⟩⟩, ⟨.polynomial 48, [9, 89, 8], ⟨89, true, (486037/1000000)⟩⟩, ⟨.polynomial 49, [27, 83, 72], ⟨239, true, (455863/1000000)⟩⟩, ⟨.polynomial 50, [88, 85, 32], ⟨248, true, (1461/5000)⟩⟩, ⟨.polynomial 51, [10, 86, 32], ⟨258, true, (396283/1000000)⟩⟩, ⟨.polynomial 52, [29, 86, 65], ⟨269, true, (374833/1000000)⟩⟩]
def state6 : List Endpoint := [⟨269, true, (374833/1000000)⟩, ⟨258, true, (396283/1000000)⟩, ⟨248, true, (1461/5000)⟩, ⟨239, true, (455863/1000000)⟩, ⟨89, true, (486037/1000000)⟩, ⟨69, true, (324009/1000000)⟩, ⟨59, true, (28267/100000)⟩, ⟨49, true, (190027/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [54, 36, 72], ⟨347, false, (11651/20000)⟩⟩, ⟨.polynomial 54, [79, 78, 34], ⟨389, true, (51401/125000)⟩⟩, ⟨.polynomial 55, [74, 31, 70], ⟨148, true, (390327/1000000)⟩⟩, ⟨.polynomial 56, [33, 46], ⟨67, true, (17547/125000)⟩⟩, ⟨.polynomial 57, [2, 55], ⟨358, true, (143989/1000000)⟩⟩, ⟨.polynomial 58, [2, 50], ⟨489, true, (209337/1000000)⟩⟩, ⟨.polynomial 59, [108], ⟨13, true, (279/1000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [71, 95, 102, 31, 70, 66], ⟨69, false, (124279/250000)⟩⟩]
def state7 : List Endpoint := [⟨69, false, (124279/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨489, true, (209337/1000000)⟩, ⟨358, true, (143989/1000000)⟩, ⟨67, true, (17547/125000)⟩, ⟨148, true, (390327/1000000)⟩, ⟨389, true, (51401/125000)⟩, ⟨347, false, (11651/20000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨69, false, (124279/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨489, true, (209337/1000000)⟩, ⟨358, true, (143989/1000000)⟩, ⟨67, true, (17547/125000)⟩, ⟨148, true, (390327/1000000)⟩, ⟨347, false, (11651/20000)⟩, ⟨269, true, (374833/1000000)⟩, ⟨258, true, (396283/1000000)⟩, ⟨248, true, (1461/5000)⟩, ⟨239, true, (455863/1000000)⟩, ⟨89, true, (486037/1000000)⟩, ⟨69, true, (324009/1000000)⟩, ⟨59, true, (28267/100000)⟩, ⟨49, true, (190027/500000)⟩, ⟨14, true, (167471/500000)⟩, ⟨38, true, (61013/200000)⟩, ⟨268, false, (43319/250000)⟩, ⟨28, true, (368239/1000000)⟩, ⟨256, true, (72883/500000)⟩, ⟨168, true, (33027/200000)⟩, ⟨48, true, (66973/250000)⟩, ⟨26, true, (182239/1000000)⟩, ⟨47, true, (74471/500000)⟩, ⟨46, true, (95923/500000)⟩, ⟨478, true, (204327/1000000)⟩, ⟨479, true, (2158/15625)⟩, ⟨137, true, (81591/500000)⟩, ⟨127, true, (459/2500)⟩, ⟨26, false, (52503/200000)⟩, ⟨189, false, (59293994181/125000000000)⟩, ⟨179, false, (600514939/3906250000)⟩, ⟨158, false, (327430587941/500000000000)⟩, ⟨148, false, (139065021/250000000)⟩, ⟨139, false, (65760205827/125000000000)⟩, ⟨135, false, (833901/1000000)⟩, ⟨134, false, (3354924483/4000000000)⟩, ⟨289, false, (207721/250000)⟩, ⟨129, false, (48396791531/125000000000)⟩, ⟨249, false, (207721/250000)⟩, ⟨89, false, (35423567097/50000000000)⟩, ⟨59, false, (18642299841/40000000000)⟩, ⟨15, false, (114643875579/250000000000)⟩, ⟨14, false, (137479/250000)⟩, ⟨28, false, (112128727/250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (78530584113/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (645075517/4000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (135383/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (185339929551/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (166099/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (547756498809/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26429289519/40000000000)⟩, ⟨245, true, (29648173203/125000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (1462094191/3125000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (164468591861/500000000000)⟩, ⟨45, true, (233034737713/1000000000000)⟩, ⟨35, true, (135383/200000)⟩, ⟨34, true, (26463917193/50000000000)⟩, ⟨29, true, (18859858599/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (22280154309/62500000000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 32, 35, 36, 37, 40, 44, 47, 51, 53, 54, 55, 57, 58, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 114, 115, 116, 117, 118] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [44, 67, 73, 22, 82, 37], ⟨269, false, (45503/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [45, 68, 74, 23, 80, 72, 54], ⟨456, true, (151933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [46, 69, 75, 24, 17, 72, 7], ⟨146, true, (212499/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [47, 70, 76, 25, 24, 12], ⟨468, true, (23227/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [48, 71, 77, 26, 18, 72, 6], ⟨469, true, (157453/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [49, 72, 78, 27, 81, 13], ⟨568, true, (89591/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [50, 73, 79, 28, 81, 34, 53], ⟨167, true, (22357/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [51, 74, 80, 29, 18, 72], ⟨689, true, (244681/1000000)⟩⟩]
def state8 : List Endpoint := [⟨689, true, (244681/1000000)⟩, ⟨167, true, (22357/200000)⟩, ⟨568, true, (89591/500000)⟩, ⟨469, true, (157453/500000)⟩, ⟨468, true, (23227/200000)⟩, ⟨146, true, (212499/500000)⟩, ⟨456, true, (151933/1000000)⟩, ⟨269, false, (45503/100000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [51, 59, 83, 31, 21, 60, 57], ⟨579, true, (31269/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 59, 84, 86, 93, 80, 79], ⟨247, true, (13891/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 60, 85, 87, 34, 8, 7], ⟨467, true, (43081/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [52, 2, 83, 88, 33, 30, 18], ⟨267, true, (201263/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [53, 3, 84, 89, 30, 20, 77], ⟨278, true, (438839/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [54, 4, 85, 90, 86, 7, 5], ⟨678, true, (8779/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [14, 59, 86, 18, 90, 8, 62], ⟨578, true, (43869/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 41, 81, 5, 98, 30, 89], ⟨17, true, (1501/12500)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (1501/12500)⟩, ⟨578, true, (43869/200000)⟩, ⟨678, true, (8779/62500)⟩, ⟨278, true, (438839/1000000)⟩, ⟨267, true, (201263/1000000)⟩, ⟨467, true, (43081/200000)⟩, ⟨247, true, (13891/40000)⟩, ⟨579, true, (31269/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [15, 61, 82, 4, 34, 89, 56], ⟨78, false, (64921/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,9, true⟩, [16, 62, 83, 5, 99, 29], ⟨79, true, (48529/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,4, true⟩, [17, 63, 84, 6, 87, 57], ⟨247, false, (472241/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,6, true⟩, [18, 64, 85, 7, 18], ⟨267, false, (26903/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [19, 65, 86, 8, 37, 57], ⟨278, false, (526663/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [20, 66, 87, 9, 92, 19, 73], ⟨457, true, (134513/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, false⟩, [1, 8, 89, 10, 60, 53, 52], ⟨169, false, (78897/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,2, false⟩, [60, 15, 30, 90, 41, 105], ⟨26, true, (183009/1000000)⟩⟩]
def state10 : List Endpoint := [⟨26, true, (183009/1000000)⟩, ⟨169, false, (78897/200000)⟩, ⟨457, true, (134513/1000000)⟩, ⟨278, false, (526663/1000000)⟩, ⟨267, false, (26903/100000)⟩, ⟨247, false, (472241/1000000)⟩, ⟨79, true, (48529/500000)⟩, ⟨78, false, (64921/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨26, true, (183009/1000000)⟩, ⟨169, false, (78897/200000)⟩, ⟨457, true, (134513/1000000)⟩, ⟨267, false, (26903/100000)⟩, ⟨247, false, (472241/1000000)⟩, ⟨79, true, (48529/500000)⟩, ⟨78, false, (64921/200000)⟩, ⟨17, true, (1501/12500)⟩, ⟨578, true, (43869/200000)⟩, ⟨678, true, (8779/62500)⟩, ⟨278, true, (438839/1000000)⟩, ⟨267, true, (201263/1000000)⟩, ⟨467, true, (43081/200000)⟩, ⟨167, true, (22357/200000)⟩, ⟨469, true, (157453/500000)⟩, ⟨468, true, (23227/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨489, true, (209337/1000000)⟩, ⟨358, true, (143989/1000000)⟩, ⟨148, true, (390327/1000000)⟩, ⟨347, false, (11651/20000)⟩, ⟨239, true, (455863/1000000)⟩, ⟨38, true, (61013/200000)⟩, ⟨28, true, (368239/1000000)⟩, ⟨168, true, (33027/200000)⟩, ⟨478, true, (204327/1000000)⟩, ⟨137, true, (81591/500000)⟩, ⟨26, false, (52503/200000)⟩, ⟨158, false, (327430587941/500000000000)⟩, ⟨148, false, (139065021/250000000)⟩, ⟨139, false, (65760205827/125000000000)⟩, ⟨135, false, (833901/1000000)⟩, ⟨134, false, (3354924483/4000000000)⟩, ⟨89, false, (35423567097/50000000000)⟩, ⟨59, false, (18642299841/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (645075517/4000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (135383/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (185339929551/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (166099/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (1462094191/3125000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (164468591861/500000000000)⟩, ⟨45, true, (233034737713/1000000000000)⟩, ⟨35, true, (135383/200000)⟩, ⟨34, true, (26463917193/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (22280154309/62500000000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 19, 20, 25, 26, 27, 29, 30, 34, 40, 42, 44, 49, 51, 53, 56, 57, 58, 59, 60, 64, 65, 69, 70, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 97, 100, 101, 102, 103, 104, 105, 107, 108] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [32, 38, 26, 48, 46, 41], ⟨157, true, (106433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [21, 13, 46, 50, 51, 27], ⟨136, true, (136843/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [31, 39, 27, 40, 64, 63, 25], ⟨27, true, (183067/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [32, 40, 28, 41, 35, 50], ⟨347, false, (135683/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [33, 41, 29, 42, 55, 35, 22], ⟨357, false, (251611/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [33, 42, 13, 4, 64, 21, 27], ⟨37, true, (169873/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [7, 41, 42, 19, 25, 21, 23], ⟨478, true, (103593/500000)⟩⟩, ⟨.polynomial 0, [7, 61, 60], ⟨28, true, (369009/1000000)⟩⟩]
def state11 : List Endpoint := [⟨28, true, (369009/1000000)⟩, ⟨478, true, (103593/500000)⟩, ⟨37, true, (169873/500000)⟩, ⟨357, false, (251611/500000)⟩, ⟨347, false, (135683/250000)⟩, ⟨27, true, (183067/1000000)⟩, ⟨136, true, (136843/1000000)⟩, ⟨157, true, (106433/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [2, 13, 50], ⟨39, true, (132451/250000)⟩⟩, ⟨.polynomial 60, [20, 61, 44], ⟨269, true, (387263/1000000)⟩⟩, ⟨.polynomial 61, [59, 53, 24], ⟨349, true, (250453/500000)⟩⟩, ⟨.polynomial 62, [9, 55, 35], ⟨138, true, (197489/500000)⟩⟩, ⟨.polynomial 63, [57, 56, 21], ⟨378, true, (5101/15625)⟩⟩, ⟨.polynomial 6, [51, 6, 50], ⟨148, true, (196593/500000)⟩⟩, ⟨.polynomial 64, [11, 69, 6, 70, 20], ⟨25, true, (73917/200000)⟩⟩, ⟨.polynomial 65, [66, 3, 62, 61, 47], ⟨358, true, (153277/1000000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (153277/1000000)⟩, ⟨25, true, (73917/200000)⟩, ⟨148, true, (196593/500000)⟩, ⟨378, true, (5101/15625)⟩, ⟨138, true, (197489/500000)⟩, ⟨349, true, (250453/500000)⟩, ⟨269, true, (387263/1000000)⟩, ⟨39, true, (132451/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [13, 24, 72, 26, 22], ⟨257, true, (249431/1000000)⟩⟩, ⟨.polynomial 67, [11, 54, 24, 4, 23], ⟨137, true, (43621/200000)⟩⟩, ⟨.polynomial 22, [60, 3, 70, 77, 39, 74, 52], ⟨237, true, (29979/100000)⟩⟩, ⟨.polynomial 23, [54, 4, 71, 76, 9, 75, 22], ⟨59, true, (375341/1000000)⟩⟩, ⟨.polynomial 68, [70, 76, 58, 79, 2, 78, 16], ⟨15, true, (164281/500000)⟩⟩, ⟨.polynomial 69, [61, 73, 38, 4, 60, 31, 25], ⟨589, true, (43061/200000)⟩⟩, ⟨.polynomial 70, [80, 4, 24, 38, 78, 72, 53], ⟨47, true, (183351/1000000)⟩⟩, ⟨.polynomial 28, [76, 17, 77, 4, 15, 68, 50], ⟨378, true, (89323/250000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (89323/250000)⟩, ⟨47, true, (183351/1000000)⟩, ⟨589, true, (43061/200000)⟩, ⟨15, true, (164281/500000)⟩, ⟨59, true, (375341/1000000)⟩, ⟨237, true, (29979/100000)⟩, ⟨137, true, (43621/200000)⟩, ⟨257, true, (249431/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨378, true, (89323/250000)⟩, ⟨47, true, (183351/1000000)⟩, ⟨589, true, (43061/200000)⟩, ⟨15, true, (164281/500000)⟩, ⟨59, true, (375341/1000000)⟩, ⟨137, true, (43621/200000)⟩, ⟨358, true, (153277/1000000)⟩, ⟨148, true, (196593/500000)⟩, ⟨349, true, (250453/500000)⟩, ⟨39, true, (132451/250000)⟩, ⟨28, true, (369009/1000000)⟩, ⟨37, true, (169873/500000)⟩, ⟨357, false, (251611/500000)⟩, ⟨78, false, (64921/200000)⟩, ⟨17, true, (1501/12500)⟩, ⟨13, true, (279/1000)⟩, ⟨239, true, (455863/1000000)⟩, ⟨26, false, (52503/200000)⟩, ⟨139, false, (65760205827/125000000000)⟩, ⟨135, false, (833901/1000000)⟩, ⟨134, false, (3354924483/4000000000)⟩, ⟨89, false, (35423567097/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (645075517/4000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (166099/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (1462094191/3125000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (233034737713/1000000000000)⟩, ⟨35, true, (135383/200000)⟩, ⟨34, true, (26463917193/50000000000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 8, 10, 13, 15, 16, 18, 19, 30, 31, 40, 45, 51, 54, 55, 56, 57, 61, 62, 65, 66, 67, 74, 75, 77, 78, 79, 80, 82, 83, 84] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [31, 25, 2, 11, 4, 0, 21], ⟨357, true, (70791/200000)⟩⟩, ⟨.polynomial 29, [30, 10, 31, 17, 11, 27, 18], ⟨389, true, (239957/500000)⟩⟩, ⟨.polynomial 72, [25, 0, 24, 10, 9, 27, 20], ⟨478, true, (121447/500000)⟩⟩, ⟨.polynomial 31, [37, 26, 35, 30, 14, 27, 15], ⟨14, true, (90559/250000)⟩⟩, ⟨.polynomial 73, [3, 11, 4, 28, 10, 27, 24], ⟨578, true, (31453/125000)⟩⟩, ⟨.polynomial 74, [40, 27, 1, 5, 20, 2, 18], ⟨134, true, (9489/12500)⟩⟩, ⟨.polynomial 74, [26, 19, 41, 28, 21, 3, 6], ⟨14, false, (108641/250000)⟩⟩, ⟨.polynomial 39, [26, 20, 41, 29, 10, 7, 2], ⟨13, false, (359039/1000000)⟩⟩]
def state14 : List Endpoint := [⟨13, false, (359039/1000000)⟩, ⟨14, false, (108641/250000)⟩, ⟨134, true, (9489/12500)⟩, ⟨578, true, (31453/125000)⟩, ⟨14, true, (90559/250000)⟩, ⟨478, true, (121447/500000)⟩, ⟨389, true, (239957/500000)⟩, ⟨357, true, (70791/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [23, 1, 2], ⟨34, true, (150889/250000)⟩⟩, ⟨.polynomial 59, [1], ⟨15, false, (359039/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,1, false⟩, [3, 33, 24, 11, 13, 34], ⟨157, true, (114877/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [1, 0, 25, 43, 2, 39, 5], ⟨347, true, (459673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,5, true⟩, [32, 35, 17, 0, 46, 45, 2], ⟨57, false, (90207/1000000)⟩⟩]
def state15 : List Endpoint := [⟨57, false, (90207/1000000)⟩, ⟨347, true, (459673/1000000)⟩, ⟨157, true, (114877/1000000)⟩, ⟨15, false, (359039/1000000)⟩, ⟨34, true, (150889/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR hBQS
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
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  exact false_of_endpoints (index := areaIndex (0,5,7))
    (l := 45) (u := 0) (low := (93/1000)) (high := (90207/1000000))
    hstate15 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRppmpmppmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR hBQS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmppmmp
