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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRpmmpmmpm

/-! The scalar contradiction of the CR/SH route Rpmmpmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmmpmp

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-4405872173/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-173546806341/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((6636680383/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-15090909017/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-25451154747/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-53426208799/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-65916703961/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-681775039/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((32322527/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-10992227553/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((105491459/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4601971147/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-13047532269/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht13 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (3,9,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb21 := (Bracket.fact (3,9,6) false) :: tb20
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

def seeds : List Endpoint := [⟨189, false, (171589892069/250000000000)⟩, ⟨169, false, (140103298469/250000000000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨135, false, (85927/100000)⟩, ⟨349, false, (78492741127/100000000000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨125, false, (50127735067/62500000000)⟩, ⟨249, false, (27359/31250)⟩, ⟨248, false, (18079839483/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨45, false, (5129902021/7812500000)⟩, ⟨39, false, (409427770367/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨349, true, (5735754429/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨345, true, (14073/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (26751243/78125000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (53426208799/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨245, true, (29606784393/125000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (399650238669/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨37, true, (173546806341/1000000000000)⟩, ⟨35, true, (542531977191/1000000000000)⟩, ⟨34, true, (350400552281/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (171589892069/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((171589892069/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (140103298469/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((140103298469/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (1167/2500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((1167/2500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (1167/2500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((1167/2500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (861248723/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((861248723/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (650859329291/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((650859329291/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (85927/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((85927/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (78492741127/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((78492741127/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (231570765251/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((231570765251/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (27359/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((27359/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (25721388643/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((25721388643/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (25742740553/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((25742740553/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (50127735067/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((50127735067/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (27359/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((27359/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (18079839483/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((18079839483/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (51373757/78125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((51373757/78125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (367379/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((367379/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (144636010163/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((144636010163/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (873443/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((873443/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (746871/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((746871/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (64176384417/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((64176384417/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (25712845837/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((25712845837/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (5129902021/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((5129902021/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (409427770367/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((409427770367/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133842885969/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133842885969/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (5735754429/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-5735754429/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (1333/2500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-1333/2500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (14073/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-14073/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (26751243/78125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-26751243/78125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (53426208799/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-53426208799/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1333/2500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1333/2500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (29606784393/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-29606784393/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (399650238669/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-399650238669/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (25880357783/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-25880357783/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (173546806341/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-173546806341/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (542531977191/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-542531977191/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (350400552281/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-350400552281/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5507259447/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5507259447/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5537154163/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5537154163/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 4 8 9
def clause : Clause := [[(-1,[248, 679]), (-1,[489, 267]), (1,[289, 467]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (-1,[127, 489]), (1,[247, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (6,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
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
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.1
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by simpa [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 64, 39], ⟨39, true, (179773/500000)⟩⟩, ⟨.polynomial 1, [56, 51, 33], ⟨249, true, (49963/125000)⟩⟩, ⟨.polynomial 1, [15, 52, 34], ⟨247, false, (43093/62500)⟩⟩, ⟨.polynomial 2, [60, 49, 59, 50, 20], ⟨146, true, (85711/500000)⟩⟩, ⟨.polynomial 3, [61, 40, 58, 41, 19], ⟨148, true, (96891/500000)⟩⟩, ⟨.polynomial 4, [75, 40, 74, 41, 27], ⟨589, true, (96119/1000000)⟩⟩, ⟨.polynomial 5, [85, 43, 78, 63, 18], ⟨14, true, (21783/100000)⟩⟩, ⟨.polynomial 6, [0, 38, 79, 41, 10], ⟨17, true, (49491/500000)⟩⟩]
def state0 : List Endpoint := [⟨17, true, (49491/500000)⟩, ⟨14, true, (21783/100000)⟩, ⟨589, true, (96119/1000000)⟩, ⟨148, true, (96891/500000)⟩, ⟨146, true, (85711/500000)⟩, ⟨247, false, (43093/62500)⟩, ⟨249, true, (49963/125000)⟩, ⟨39, true, (179773/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [65, 39, 61, 42, 11], ⟨127, true, (174447/1000000)⟩⟩, ⟨.polynomial 8, [56, 40, 52, 43, 12], ⟨137, true, (21289/100000)⟩⟩, ⟨.polynomial 9, [76, 36, 73, 38, 29], ⟨689, true, (121157/1000000)⟩⟩, ⟨.polynomial 10, [65, 5, 60, 47, 22], ⟨489, true, (13863/125000)⟩⟩, ⟨.polynomial 11, [11, 47, 81, 56, 33], ⟨359, true, (68941/500000)⟩⟩, ⟨.polynomial 12, [82, 1, 76, 48, 34], ⟨589, true, (58023/500000)⟩⟩, ⟨.polynomial 13, [64, 52, 63, 53, 30], ⟨789, true, (61577/500000)⟩⟩, ⟨.polynomial 14, [43, 96, 81, 72, 83, 71, 29], ⟨16, true, (159039/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (159039/1000000)⟩, ⟨789, true, (61577/500000)⟩, ⟨589, true, (58023/500000)⟩, ⟨359, true, (68941/500000)⟩, ⟨489, true, (13863/125000)⟩, ⟨689, true, (121157/1000000)⟩, ⟨137, true, (21289/100000)⟩, ⟨127, true, (174447/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [73, 58, 50, 77, 7, 62, 13], ⟨136, true, (107993/1000000)⟩⟩, ⟨.polynomial 16, [54, 56, 48, 61, 51, 4, 21], ⟨457, true, (4749/50000)⟩⟩, ⟨.polynomial 17, [42, 11, 82, 14, 83, 52, 20], ⟨67, true, (26627/200000)⟩⟩, ⟨.polynomial 18, [58, 76, 69, 66, 78, 53, 21], ⟨237, true, (134021/500000)⟩⟩, ⟨.polynomial 19, [44, 77, 70, 16, 71, 54, 22], ⟨267, true, (39193/200000)⟩⟩, ⟨.polynomial 20, [50, 68, 60, 58, 8, 55, 23], ⟨357, true, (189283/1000000)⟩⟩, ⟨.polynomial 21, [76, 49, 10, 13, 71, 56, 35], ⟨178, true, (7841/62500)⟩⟩, ⟨.polynomial 22, [77, 47, 11, 2, 21, 48, 32], ⟨467, true, (2423/25000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (2423/25000)⟩, ⟨178, true, (7841/62500)⟩, ⟨357, true, (189283/1000000)⟩, ⟨267, true, (39193/200000)⟩, ⟨237, true, (134021/500000)⟩, ⟨67, true, (26627/200000)⟩, ⟨457, true, (4749/50000)⟩, ⟨136, true, (107993/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [72, 51, 61, 63, 71, 53, 30], ⟨479, true, (3223/31250)⟩⟩, ⟨.polynomial 24, [106, 14, 81, 88, 103, 13, 34], ⟨46, true, (55011/500000)⟩⟩, ⟨.polynomial 25, [106, 11, 97, 75, 103, 12, 44], ⟨257, true, (55549/500000)⟩⟩, ⟨.polynomial 26, [84, 12, 61, 76, 18, 15, 27], ⟨247, true, (43579/200000)⟩⟩, ⟨.polynomial 27, [2, 94, 61], ⟨48, true, (148011/500000)⟩⟩, ⟨.polynomial 28, [13, 95, 57], ⟨18, true, (345039/1000000)⟩⟩, ⟨.polynomial 29, [11, 94, 54], ⟨69, true, (63827/200000)⟩⟩, ⟨.polynomial 30, [11, 81, 70], ⟨239, true, (227021/500000)⟩⟩]
def state3 : List Endpoint := [⟨239, true, (227021/500000)⟩, ⟨69, true, (63827/200000)⟩, ⟨18, true, (345039/1000000)⟩, ⟨48, true, (148011/500000)⟩, ⟨247, true, (43579/200000)⟩, ⟨257, true, (55549/500000)⟩, ⟨46, true, (55011/500000)⟩, ⟨479, true, (3223/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [4, 82, 7], ⟨249, true, (414031/1000000)⟩⟩, ⟨.polynomial 32, [6, 24, 64], ⟨125, true, (75709/200000)⟩⟩, ⟨.polynomial 33, [13, 86, 59], ⟨278, true, (76393/200000)⟩⟩, ⟨.polynomial 34, [14, 85, 59], ⟨269, true, (76393/200000)⟩⟩, ⟨.polynomial 35, [82, 78, 12], ⟨347, true, (7073/25000)⟩⟩, ⟨.polynomial 36, [27, 76, 64], ⟨139, true, (39889/100000)⟩⟩, ⟨.polynomial 37, [79, 78, 27], ⟨389, true, (307157/1000000)⟩⟩, ⟨.polynomial 38, [21, 73, 70], ⟨145, true, (14049/50000)⟩⟩]
def state4 : List Endpoint := [⟨145, true, (14049/50000)⟩, ⟨389, true, (307157/1000000)⟩, ⟨139, true, (39889/100000)⟩, ⟨347, true, (7073/25000)⟩, ⟨269, true, (76393/200000)⟩, ⟨278, true, (76393/200000)⟩, ⟨125, true, (75709/200000)⟩, ⟨249, true, (414031/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨145, true, (14049/50000)⟩, ⟨389, true, (307157/1000000)⟩, ⟨139, true, (39889/100000)⟩, ⟨347, true, (7073/25000)⟩, ⟨269, true, (76393/200000)⟩, ⟨278, true, (76393/200000)⟩, ⟨125, true, (75709/200000)⟩, ⟨249, true, (414031/1000000)⟩, ⟨239, true, (227021/500000)⟩, ⟨69, true, (63827/200000)⟩, ⟨18, true, (345039/1000000)⟩, ⟨48, true, (148011/500000)⟩, ⟨257, true, (55549/500000)⟩, ⟨46, true, (55011/500000)⟩, ⟨479, true, (3223/31250)⟩, ⟨178, true, (7841/62500)⟩, ⟨357, true, (189283/1000000)⟩, ⟨237, true, (134021/500000)⟩, ⟨67, true, (26627/200000)⟩, ⟨136, true, (107993/1000000)⟩, ⟨16, true, (159039/1000000)⟩, ⟨789, true, (61577/500000)⟩, ⟨589, true, (58023/500000)⟩, ⟨489, true, (13863/125000)⟩, ⟨137, true, (21289/100000)⟩, ⟨127, true, (174447/1000000)⟩, ⟨17, true, (49491/500000)⟩, ⟨148, true, (96891/500000)⟩, ⟨146, true, (85711/500000)⟩, ⟨169, false, (140103298469/250000000000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨135, false, (85927/100000)⟩, ⟨349, false, (78492741127/100000000000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨125, false, (50127735067/62500000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨39, false, (409427770367/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨345, true, (14073/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨245, true, (29606784393/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨35, true, (542531977191/1000000000000)⟩, ⟨34, true, (350400552281/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23, 24, 25, 26, 28, 30, 31, 32, 35, 36, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 61, 63, 64, 67, 68, 69, 70, 71, 73, 74, 75, 76, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 94, 96, 97, 98, 100, 102, 103, 104, 106, 107, 109, 111, 113, 115, 116, 119, 120, 121, 122] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [56, 14, 50], ⟨149, true, (18071/62500)⟩⟩, ⟨.polynomial 40, [16, 51, 22], ⟨189, true, (34161/100000)⟩⟩, ⟨.polynomial 41, [6, 31], ⟨126, true, (172719/1000000)⟩⟩, ⟨.polynomial 42, [79], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 43, [4], ⟨134, false, (35951/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 59, 31, 87, 93, 79, 78], ⟨247, true, (118991/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [52, 60, 32, 88, 17, 64, 33], ⟨478, true, (5481/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [52, 58, 86, 27, 87, 51], ⟨69, false, (322171/500000)⟩⟩]
def state5 : List Endpoint := [⟨69, false, (322171/500000)⟩, ⟨478, true, (5481/40000)⟩, ⟨247, true, (118991/500000)⟩, ⟨134, false, (35951/50000)⟩, ⟨123, true, (279/1000)⟩, ⟨126, true, (172719/1000000)⟩, ⟨189, true, (34161/100000)⟩, ⟨149, true, (18071/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [53, 59, 87, 28, 91, 8, 66], ⟨456, true, (34263/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [54, 60, 88, 29, 86, 7], ⟨689, true, (128953/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 59, 88, 28, 93, 1, 67], ⟨457, true, (123289/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [55, 1, 20, 90, 100, 86, 19], ⟨236, true, (65721/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [55, 77, 84, 0, 24, 28, 1], ⟨567, true, (25287/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [56, 78, 85, 1, 38, 37, 69], ⟨167, true, (31341/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,3, true⟩, [56, 73, 83, 31, 103, 62], ⟨37, false, (149949/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [57, 74, 84, 32, 83, 16], ⟨789, true, (63359/500000)⟩⟩]
def state6 : List Endpoint := [⟨789, true, (63359/500000)⟩, ⟨37, false, (149949/250000)⟩, ⟨167, true, (31341/250000)⟩, ⟨567, true, (25287/200000)⟩, ⟨236, true, (65721/500000)⟩, ⟨457, true, (123289/1000000)⟩, ⟨689, true, (128953/1000000)⟩, ⟨456, true, (34263/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [56, 70, 41, 28, 59, 52, 11], ⟨347, false, (647077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [55, 68, 87, 14, 11, 73, 10], ⟨467, true, (118619/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [56, 69, 88, 15, 25, 17, 41], ⟨469, true, (41323/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [56, 9, 23, 89, 105, 29, 99], ⟨16, true, (202961/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [57, 4, 89, 25, 106, 30, 100], ⟨17, true, (119773/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 49, 40, 86, 110, 109, 107], ⟨26, true, (26411/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [5, 4, 84, 87, 18, 95, 47], ⟨126, true, (122587/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [58, 4, 83, 88, 89, 25], ⟨136, true, (27609/250000)⟩⟩]
def state7 : List Endpoint := [⟨136, true, (27609/250000)⟩, ⟨126, true, (122587/500000)⟩, ⟨26, true, (26411/250000)⟩, ⟨17, true, (119773/1000000)⟩, ⟨16, true, (202961/1000000)⟩, ⟨469, true, (41323/250000)⟩, ⟨467, true, (118619/1000000)⟩, ⟨347, false, (647077/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [57, 75, 85, 0, 27, 80, 17], ⟨467, true, (127607/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [57, 75, 84, 49, 92, 25, 82], ⟨457, true, (24963/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [57, 80, 82, 0, 114, 113, 112], ⟨27, true, (25271/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [58, 81, 83, 1, 100, 33], ⟨127, true, (36329/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [59, 82, 84, 2, 64, 23], ⟨347, false, (524793/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [59, 79, 43, 85, 42, 9, 38], ⟨67, true, (172217/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [60, 80, 44, 86, 106, 26, 38], ⟨237, true, (313873/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [61, 81, 45, 87, 86, 82, 21], ⟨678, true, (50081/500000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (50081/500000)⟩, ⟨237, true, (313873/1000000)⟩, ⟨67, true, (172217/1000000)⟩, ⟨347, false, (524793/1000000)⟩, ⟨127, true, (36329/200000)⟩, ⟨27, true, (25271/200000)⟩, ⟨457, true, (24963/200000)⟩, ⟨467, true, (127607/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨678, true, (50081/500000)⟩, ⟨237, true, (313873/1000000)⟩, ⟨67, true, (172217/1000000)⟩, ⟨347, false, (524793/1000000)⟩, ⟨127, true, (36329/200000)⟩, ⟨27, true, (25271/200000)⟩, ⟨467, true, (127607/1000000)⟩, ⟨126, true, (122587/500000)⟩, ⟨26, true, (26411/250000)⟩, ⟨17, true, (119773/1000000)⟩, ⟨16, true, (202961/1000000)⟩, ⟨469, true, (41323/250000)⟩, ⟨37, false, (149949/250000)⟩, ⟨167, true, (31341/250000)⟩, ⟨567, true, (25287/200000)⟩, ⟨236, true, (65721/500000)⟩, ⟨689, true, (128953/1000000)⟩, ⟨456, true, (34263/250000)⟩, ⟨134, false, (35951/50000)⟩, ⟨149, true, (18071/62500)⟩, ⟨145, true, (14049/50000)⟩, ⟨139, true, (39889/100000)⟩, ⟨269, true, (76393/200000)⟩, ⟨257, true, (55549/500000)⟩, ⟨589, true, (58023/500000)⟩, ⟨137, true, (21289/100000)⟩, ⟨146, true, (85711/500000)⟩, ⟨169, false, (140103298469/250000000000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨135, false, (85927/100000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨345, true, (14073/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨35, true, (542531977191/1000000000000)⟩, ⟨34, true, (350400552281/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 17, 18, 19, 20, 22, 23, 27, 31, 32, 34, 36, 44, 54, 56, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [27, 44, 45, 13, 20, 17, 52], ⟨457, true, (26301/200000)⟩⟩, ⟨.polynomial 44, [76, 10, 50], ⟨15, true, (305773/1000000)⟩⟩, ⟨.polynomial 45, [12, 74, 48], ⟨18, true, (388961/1000000)⟩⟩, ⟨.polynomial 46, [5, 74, 47], ⟨69, true, (358217/1000000)⟩⟩, ⟨.polynomial 47, [19, 71, 64], ⟨234, true, (158721/500000)⟩⟩, ⟨.polynomial 48, [6, 69, 59], ⟨239, true, (499873/1000000)⟩⟩, ⟨.polynomial 49, [29, 10, 55], ⟨125, true, (385743/1000000)⟩⟩, ⟨.polynomial 50, [67, 64, 13], ⟨347, true, (313607/1000000)⟩⟩]
def state9 : List Endpoint := [⟨347, true, (313607/1000000)⟩, ⟨125, true, (385743/1000000)⟩, ⟨239, true, (499873/1000000)⟩, ⟨234, true, (158721/500000)⟩, ⟨69, true, (358217/1000000)⟩, ⟨18, true, (388961/1000000)⟩, ⟨15, true, (305773/1000000)⟩, ⟨457, true, (26301/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [68, 63, 19], ⟨349, true, (87823/250000)⟩⟩, ⟨.polynomial 52, [65, 64, 25], ⟨389, true, (314953/1000000)⟩⟩, ⟨.polynomial 53, [9, 61, 59], ⟨145, true, (63501/200000)⟩⟩, ⟨.polynomial 54, [60, 25, 24], ⟨156, true, (344799/1000000)⟩⟩, ⟨.polynomial 55, [73, 69, 72, 37, 15], ⟨136, true, (16527/125000)⟩⟩, ⟨.polynomial 56, [8, 64, 81, 5, 31], ⟨247, true, (136809/500000)⟩⟩, ⟨.polynomial 3, [82, 67, 80, 3, 51], ⟨148, true, (210119/1000000)⟩⟩, ⟨.polynomial 7, [83, 64, 8, 66, 44], ⟨127, true, (183079/1000000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (183079/1000000)⟩, ⟨148, true, (210119/1000000)⟩, ⟨247, true, (136809/500000)⟩, ⟨136, true, (16527/125000)⟩, ⟨156, true, (344799/1000000)⟩, ⟨145, true, (63501/200000)⟩, ⟨389, true, (314953/1000000)⟩, ⟨349, true, (87823/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [82, 40, 79, 69, 52], ⟨489, true, (117653/1000000)⟩⟩, ⟨.polynomial 12, [91, 0, 87, 69, 60], ⟨589, true, (59167/500000)⟩⟩, ⟨.polynomial 13, [82, 8, 81, 72, 56], ⟨789, true, (25541/200000)⟩⟩, ⟨.polynomial 19, [63, 87, 83, 45, 41, 70, 47], ⟨267, true, (216479/1000000)⟩⟩, ⟨.polynomial 57, [39, 76, 41, 70, 11, 66, 38], ⟨689, true, (33607/250000)⟩⟩, ⟨.polynomial 23, [83, 66, 10, 75, 82, 68, 53], ⟨479, true, (13413/125000)⟩⟩, ⟨.polynomial 24, [103, 1, 89, 92, 30, 5, 56], ⟨46, true, (28781/250000)⟩⟩, ⟨.polynomial 25, [103, 4, 98, 86, 28, 5, 63], ⟨257, true, (116779/1000000)⟩⟩]
def state11 : List Endpoint := [⟨257, true, (116779/1000000)⟩, ⟨46, true, (28781/250000)⟩, ⟨479, true, (13413/125000)⟩, ⟨689, true, (33607/250000)⟩, ⟨267, true, (216479/1000000)⟩, ⟨789, true, (25541/200000)⟩, ⟨589, true, (59167/500000)⟩, ⟨489, true, (117653/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [1, 96, 74], ⟨48, true, (75281/250000)⟩⟩, ⟨.polynomial 31, [11, 89, 3], ⟨249, true, (236961/500000)⟩⟩, ⟨.polynomial 32, [2, 10, 75], ⟨125, true, (196429/500000)⟩⟩, ⟨.polynomial 33, [7, 92, 27], ⟨278, true, (409641/1000000)⟩⟩, ⟨.polynomial 34, [8, 92, 72], ⟨269, true, (402479/1000000)⟩⟩, ⟨.polynomial 37, [85, 84, 8], ⟨389, true, (80107/250000)⟩⟩, ⟨.polynomial 39, [81, 8, 75], ⟨149, true, (36663/125000)⟩⟩, ⟨.polynomial 58, [19, 60], ⟨146, true, (37493/200000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (37493/200000)⟩, ⟨149, true, (36663/125000)⟩, ⟨389, true, (80107/250000)⟩, ⟨269, true, (402479/1000000)⟩, ⟨278, true, (409641/1000000)⟩, ⟨125, true, (196429/500000)⟩, ⟨249, true, (236961/500000)⟩, ⟨48, true, (75281/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 42, [27], ⟨123, true, (158721/500000)⟩⟩, ⟨.polynomial 59, [31], ⟨13, true, (305773/1000000)⟩⟩, ⟨.polynomial 43, [23], ⟨134, false, (136499/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [77, 84, 44, 110, 12, 52, 3], ⟨467, true, (129699/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [78, 85, 45, 111, 11, 89, 21], ⟨478, true, (140131/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [78, 83, 109, 47, 113, 26, 90], ⟨456, true, (141601/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [78, 17, 34, 110, 120, 107, 32], ⟨236, true, (136321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [78, 99, 106, 0, 12, 97, 28], ⟨156, true, (364639/1000000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (364639/1000000)⟩, ⟨236, true, (136321/1000000)⟩, ⟨456, true, (141601/1000000)⟩, ⟨478, true, (140131/1000000)⟩, ⟨467, true, (129699/1000000)⟩, ⟨134, false, (136499/200000)⟩, ⟨13, true, (305773/1000000)⟩, ⟨123, true, (158721/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨156, true, (364639/1000000)⟩, ⟨236, true, (136321/1000000)⟩, ⟨456, true, (141601/1000000)⟩, ⟨478, true, (140131/1000000)⟩, ⟨467, true, (129699/1000000)⟩, ⟨134, false, (136499/200000)⟩, ⟨13, true, (305773/1000000)⟩, ⟨123, true, (158721/500000)⟩, ⟨146, true, (37493/200000)⟩, ⟨149, true, (36663/125000)⟩, ⟨389, true, (80107/250000)⟩, ⟨269, true, (402479/1000000)⟩, ⟨278, true, (409641/1000000)⟩, ⟨125, true, (196429/500000)⟩, ⟨249, true, (236961/500000)⟩, ⟨257, true, (116779/1000000)⟩, ⟨46, true, (28781/250000)⟩, ⟨479, true, (13413/125000)⟩, ⟨689, true, (33607/250000)⟩, ⟨589, true, (59167/500000)⟩, ⟨489, true, (117653/1000000)⟩, ⟨127, true, (183079/1000000)⟩, ⟨136, true, (16527/125000)⟩, ⟨145, true, (63501/200000)⟩, ⟨347, true, (313607/1000000)⟩, ⟨239, true, (499873/1000000)⟩, ⟨234, true, (158721/500000)⟩, ⟨69, true, (358217/1000000)⟩, ⟨18, true, (388961/1000000)⟩, ⟨457, true, (26301/200000)⟩, ⟨237, true, (313873/1000000)⟩, ⟨347, false, (524793/1000000)⟩, ⟨27, true, (25271/200000)⟩, ⟨126, true, (122587/500000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨137, true, (21289/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨135, false, (85927/100000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨35, true, (542531977191/1000000000000)⟩, ⟨34, true, (350400552281/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 24, 27, 29, 32, 34, 35, 36, 37, 39, 41, 43, 45, 47, 52, 61, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [48, 68, 74, 1, 21, 36, 59], ⟨167, true, (3961/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [48, 63, 72, 31, 71, 11], ⟨789, true, (64199/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [46, 57, 74, 35, 16, 11, 22], ⟨469, true, (88877/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [46, 21, 14, 75, 89, 31, 83], ⟨16, true, (229059/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [47, 2, 75, 16, 90, 32, 84], ⟨17, true, (62219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 13, 27, 73, 44, 42], ⟨169, false, (138017/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [37, 10, 71, 74, 95, 94, 38], ⟨26, true, (11383/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [38, 11, 72, 75, 14, 82, 28], ⟨126, true, (278331/1000000)⟩⟩]
def state14 : List Endpoint := [⟨126, true, (278331/1000000)⟩, ⟨26, true, (11383/100000)⟩, ⟨169, false, (138017/250000)⟩, ⟨17, true, (62219/500000)⟩, ⟨16, true, (229059/1000000)⟩, ⟨469, true, (88877/500000)⟩, ⟨789, true, (64199/500000)⟩, ⟨167, true, (3961/31250)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [48, 63, 72, 30, 32, 67, 11], ⟨467, true, (8381/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 66, 68, 38, 94, 93, 15], ⟨37, true, (361833/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [48, 67, 69, 39, 85, 23], ⟨127, true, (184497/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [49, 68, 70, 40, 53, 16], ⟨347, false, (502821/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [49, 66, 29, 71, 28, 8, 39], ⟨67, true, (37949/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [50, 67, 30, 72, 39, 20, 38], ⟨237, true, (353787/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [51, 68, 31, 73, 72, 69, 32], ⟨678, true, (101253/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 68, 69, 14, 38, 17, 75], ⟨457, true, (69503/500000)⟩⟩]
def state15 : List Endpoint := [⟨457, true, (69503/500000)⟩, ⟨678, true, (101253/1000000)⟩, ⟨237, true, (353787/1000000)⟩, ⟨67, true, (37949/200000)⟩, ⟨347, false, (502821/1000000)⟩, ⟨127, true, (184497/1000000)⟩, ⟨37, true, (361833/1000000)⟩, ⟨467, true, (8381/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 0, [6, 94, 78], ⟨39, true, (547833/1000000)⟩⟩, ⟨.polynomial 44, [99, 12, 74], ⟨15, true, (155219/500000)⟩⟩, ⟨.polynomial 45, [14, 97, 73], ⟨18, true, (415059/1000000)⟩⟩, ⟨.polynomial 46, [6, 97, 72], ⟨69, true, (75149/200000)⟩⟩, ⟨.polynomial 47, [21, 94, 88], ⟨234, true, (322321/1000000)⟩⟩, ⟨.polynomial 48, [7, 92, 83], ⟨239, true, (539787/1000000)⟩⟩, ⟨.polynomial 49, [37, 11, 79], ⟨125, true, (98569/250000)⟩⟩, ⟨.polynomial 50, [91, 88, 14], ⟨347, true, (10003/31250)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (10003/31250)⟩, ⟨125, true, (98569/250000)⟩, ⟨239, true, (539787/1000000)⟩, ⟨234, true, (322321/1000000)⟩, ⟨69, true, (75149/200000)⟩, ⟨18, true, (415059/1000000)⟩, ⟨15, true, (155219/500000)⟩, ⟨39, true, (547833/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨347, true, (10003/31250)⟩, ⟨125, true, (98569/250000)⟩, ⟨239, true, (539787/1000000)⟩, ⟨234, true, (322321/1000000)⟩, ⟨69, true, (75149/200000)⟩, ⟨18, true, (415059/1000000)⟩, ⟨15, true, (155219/500000)⟩, ⟨39, true, (547833/1000000)⟩, ⟨457, true, (69503/500000)⟩, ⟨678, true, (101253/1000000)⟩, ⟨237, true, (353787/1000000)⟩, ⟨347, false, (502821/1000000)⟩, ⟨126, true, (278331/1000000)⟩, ⟨26, true, (11383/100000)⟩, ⟨17, true, (62219/500000)⟩, ⟨16, true, (229059/1000000)⟩, ⟨469, true, (88877/500000)⟩, ⟨789, true, (64199/500000)⟩, ⟨156, true, (364639/1000000)⟩, ⟨456, true, (141601/1000000)⟩, ⟨134, false, (136499/200000)⟩, ⟨146, true, (37493/200000)⟩, ⟨149, true, (36663/125000)⟩, ⟨269, true, (402479/1000000)⟩, ⟨589, true, (59167/500000)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨137, true, (21289/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨135, false, (85927/100000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨34, true, (350400552281/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 19, 20, 21, 22, 24, 26, 29, 32, 33, 35, 43, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [60, 55, 16], ⟨349, true, (181877/500000)⟩⟩, ⟨.polynomial 53, [9, 52, 50], ⟨145, true, (162503/500000)⟩⟩, ⟨.polynomial 55, [63, 59, 62, 30, 13], ⟨136, true, (68997/500000)⟩⟩, ⟨.polynomial 56, [6, 54, 70, 3, 23], ⟨247, true, (73499/250000)⟩⟩, ⟨.polynomial 3, [71, 57, 69, 2, 42], ⟨148, true, (106651/500000)⟩⟩, ⟨.polynomial 7, [72, 54, 6, 56, 35], ⟨127, true, (184779/1000000)⟩⟩, ⟨.polynomial 10, [71, 30, 68, 59, 43], ⟨489, true, (29607/250000)⟩⟩, ⟨.polynomial 12, [80, 0, 76, 59, 51], ⟨589, true, (118597/1000000)⟩⟩]
def state17 : List Endpoint := [⟨589, true, (118597/1000000)⟩, ⟨489, true, (29607/250000)⟩, ⟨127, true, (184779/1000000)⟩, ⟨148, true, (106651/500000)⟩, ⟨247, true, (73499/250000)⟩, ⟨136, true, (68997/500000)⟩, ⟨145, true, (162503/500000)⟩, ⟨349, true, (181877/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 19, [53, 75, 71, 29, 31, 59, 37], ⟨267, true, (111881/500000)⟩⟩, ⟨.polynomial 60, [9, 57, 63, 7, 8, 58, 42], ⟨479, true, (109189/1000000)⟩⟩, ⟨.polynomial 57, [32, 66, 37, 60, 9, 57, 30], ⟨689, true, (8993/62500)⟩⟩, ⟨.polynomial 24, [90, 0, 77, 80, 24, 4, 46], ⟨46, true, (739/6250)⟩⟩, ⟨.polynomial 25, [90, 29, 86, 74, 37, 4, 53], ⟨257, true, (29239/250000)⟩⟩, ⟨.polynomial 27, [1, 84, 63], ⟨48, true, (3803/12500)⟩⟩, ⟨.polynomial 31, [10, 77, 4], ⟨249, true, (99237/200000)⟩⟩, ⟨.polynomial 32, [2, 9, 64], ⟨125, true, (78947/200000)⟩⟩]
def state18 : List Endpoint := [⟨125, true, (78947/200000)⟩, ⟨249, true, (99237/200000)⟩, ⟨48, true, (3803/12500)⟩, ⟨257, true, (29239/250000)⟩, ⟨46, true, (739/6250)⟩, ⟨689, true, (8993/62500)⟩, ⟨479, true, (109189/1000000)⟩, ⟨267, true, (111881/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 33, [7, 80, 25], ⟨278, true, (83603/200000)⟩⟩, ⟨.polynomial 34, [8, 80, 62], ⟨269, true, (204881/500000)⟩⟩, ⟨.polynomial 37, [74, 73, 7], ⟨389, true, (10309/31250)⟩⟩, ⟨.polynomial 39, [70, 9, 65], ⟨149, true, (295189/1000000)⟩⟩, ⟨.polynomial 58, [38, 50], ⟨146, true, (49563/250000)⟩⟩, ⟨.polynomial 42, [24], ⟨123, true, (322321/1000000)⟩⟩, ⟨.polynomial 59, [28], ⟨13, true, (155219/500000)⟩⟩, ⟨.polynomial 43, [21], ⟨134, false, (337497/500000)⟩⟩]
def state19 : List Endpoint := [⟨134, false, (337497/500000)⟩, ⟨13, true, (155219/500000)⟩, ⟨123, true, (322321/1000000)⟩, ⟨146, true, (49563/250000)⟩, ⟨149, true, (295189/1000000)⟩, ⟨389, true, (10309/31250)⟩, ⟨269, true, (204881/500000)⟩, ⟨278, true, (83603/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 73, 38, 98, 12, 43, 3], ⟨467, true, (33591/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [68, 74, 39, 99, 11, 78, 20], ⟨478, true, (35261/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [68, 73, 97, 41, 101, 24, 79], ⟨456, true, (28507/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [68, 16, 31, 98, 107, 95, 29], ⟨236, true, (140571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [68, 88, 94, 0, 12, 86, 26], ⟨156, true, (37003/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [69, 89, 95, 1, 23, 57, 80], ⟨167, true, (5081/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [69, 84, 93, 40, 92, 11], ⟨789, true, (25919/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [67, 78, 95, 43, 16, 11, 24], ⟨469, true, (90541/500000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (90541/500000)⟩, ⟨789, true, (25919/200000)⟩, ⟨167, true, (5081/40000)⟩, ⟨156, true, (37003/100000)⟩, ⟨236, true, (140571/1000000)⟩, ⟨456, true, (28507/200000)⟩, ⟨478, true, (35261/250000)⟩, ⟨467, true, (33591/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [67, 21, 14, 96, 109, 37, 104], ⟨16, true, (48747/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [68, 2, 96, 16, 110, 38, 105], ⟨17, true, (127211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 13, 31, 94, 65, 63], ⟨169, false, (137161/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [46, 10, 92, 95, 115, 114, 60], ⟨26, true, (5737/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [47, 11, 93, 96, 14, 103, 30], ⟨126, true, (11439/40000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [69, 84, 93, 34, 37, 88, 11], ⟨467, true, (27127/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [68, 87, 89, 46, 105, 22], ⟨127, true, (184871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [69, 88, 90, 47, 73, 15], ⟨347, false, (498309/1000000)⟩⟩]
def state21 : List Endpoint := [⟨347, false, (498309/1000000)⟩, ⟨127, true, (184871/1000000)⟩, ⟨467, true, (27127/200000)⟩, ⟨126, true, (11439/40000)⟩, ⟨26, true, (5737/50000)⟩, ⟨169, false, (137161/250000)⟩, ⟨17, true, (127211/1000000)⟩, ⟨16, true, (48747/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨347, false, (498309/1000000)⟩, ⟨127, true, (184871/1000000)⟩, ⟨467, true, (27127/200000)⟩, ⟨126, true, (11439/40000)⟩, ⟨26, true, (5737/50000)⟩, ⟨169, false, (137161/250000)⟩, ⟨17, true, (127211/1000000)⟩, ⟨16, true, (48747/200000)⟩, ⟨469, true, (90541/500000)⟩, ⟨789, true, (25919/200000)⟩, ⟨167, true, (5081/40000)⟩, ⟨156, true, (37003/100000)⟩, ⟨236, true, (140571/1000000)⟩, ⟨456, true, (28507/200000)⟩, ⟨134, false, (337497/500000)⟩, ⟨13, true, (155219/500000)⟩, ⟨123, true, (322321/1000000)⟩, ⟨146, true, (49563/250000)⟩, ⟨149, true, (295189/1000000)⟩, ⟨389, true, (10309/31250)⟩, ⟨269, true, (204881/500000)⟩, ⟨257, true, (29239/250000)⟩, ⟨46, true, (739/6250)⟩, ⟨689, true, (8993/62500)⟩, ⟨479, true, (109189/1000000)⟩, ⟨589, true, (118597/1000000)⟩, ⟨145, true, (162503/500000)⟩, ⟨239, true, (539787/1000000)⟩, ⟨234, true, (322321/1000000)⟩, ⟨69, true, (75149/200000)⟩, ⟨39, true, (547833/1000000)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨137, true, (21289/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨135, false, (85927/100000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨34, true, (350400552281/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 27, 28, 29, 30, 32, 38, 42, 43, 44, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [35, 52, 24, 57, 82, 15, 30], ⟨37, true, (73139/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [36, 53, 25, 58, 23, 8, 30], ⟨67, true, (12431/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [37, 54, 26, 59, 30, 18, 29], ⟨237, true, (182823/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [38, 55, 27, 60, 59, 56, 26], ⟨678, true, (51569/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 55, 56, 14, 30, 17, 62], ⟨457, true, (140723/1000000)⟩⟩, ⟨.polynomial 0, [4, 81, 65], ⟨39, true, (110339/200000)⟩⟩, ⟨.polynomial 44, [86, 12, 61], ⟨15, true, (313211/1000000)⟩⟩, ⟨.polynomial 45, [14, 84, 60], ⟨18, true, (85947/200000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (85947/200000)⟩, ⟨15, true, (313211/1000000)⟩, ⟨39, true, (110339/200000)⟩, ⟨457, true, (140723/1000000)⟩, ⟨678, true, (51569/500000)⟩, ⟨237, true, (182823/500000)⟩, ⟨67, true, (12431/62500)⟩, ⟨37, true, (73139/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 46, [6, 84, 59], ⟨69, true, (6014/15625)⟩⟩, ⟨.polynomial 47, [21, 81, 75], ⟨234, true, (326571/1000000)⟩⟩, ⟨.polynomial 48, [7, 79, 70], ⟨239, true, (275823/500000)⟩⟩, ⟨.polynomial 49, [32, 12, 66], ⟨125, true, (394827/1000000)⟩⟩, ⟨.polynomial 50, [78, 75, 14], ⟨347, true, (64327/200000)⟩⟩, ⟨.polynomial 51, [79, 74, 21], ⟨349, true, (183541/500000)⟩⟩, ⟨.polynomial 53, [9, 71, 69], ⟨145, true, (326723/1000000)⟩⟩, ⟨.polynomial 55, [82, 78, 81, 49, 15], ⟨136, true, (139243/1000000)⟩⟩]
def state23 : List Endpoint := [⟨136, true, (139243/1000000)⟩, ⟨145, true, (326723/1000000)⟩, ⟨349, true, (183541/500000)⟩, ⟨347, true, (64327/200000)⟩, ⟨125, true, (394827/1000000)⟩, ⟨239, true, (275823/500000)⟩, ⟨234, true, (326571/1000000)⟩, ⟨69, true, (6014/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 56, [6, 73, 89, 3, 30], ⟨247, true, (37383/125000)⟩⟩, ⟨.polynomial 3, [90, 76, 88, 2, 61], ⟨148, true, (21403/100000)⟩⟩, ⟨.polynomial 7, [91, 73, 6, 75, 54], ⟨127, true, (184889/1000000)⟩⟩, ⟨.polynomial 10, [90, 44, 87, 78, 62], ⟨489, true, (118517/1000000)⟩⟩, ⟨.polynomial 12, [99, 0, 95, 78, 70], ⟨589, true, (118627/1000000)⟩⟩, ⟨.polynomial 61, [95, 12, 40, 25, 10, 98, 62], ⟨36, true, (446/3125)⟩⟩, ⟨.polynomial 19, [73, 95, 91, 39, 42, 79, 57], ⟨267, true, (113681/500000)⟩⟩, ⟨.polynomial 60, [10, 77, 83, 8, 9, 78, 62], ⟨479, true, (54951/500000)⟩⟩]
def state24 : List Endpoint := [⟨479, true, (54951/500000)⟩, ⟨267, true, (113681/500000)⟩, ⟨36, true, (446/3125)⟩, ⟨589, true, (118627/1000000)⟩, ⟨489, true, (118517/1000000)⟩, ⟨127, true, (184889/1000000)⟩, ⟨148, true, (21403/100000)⟩, ⟨247, true, (37383/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 57, [42, 86, 57, 80, 10, 77, 38], ⟨689, true, (29241/200000)⟩⟩, ⟨.polynomial 24, [110, 0, 97, 100, 29, 5, 66], ⟨46, true, (29711/250000)⟩⟩, ⟨.polynomial 25, [110, 35, 106, 94, 57, 5, 73], ⟨257, true, (58601/500000)⟩⟩, ⟨.polynomial 62, [5, 1, 93], ⟨34, true, (88641/250000)⟩⟩, ⟨.polynomial 27, [2, 105, 84], ⟨48, true, (76211/250000)⟩⟩, ⟨.polynomial 31, [12, 98, 5], ⟨249, true, (250983/500000)⟩⟩, ⟨.polynomial 32, [3, 11, 85], ⟨125, true, (395091/1000000)⟩⟩, ⟨.polynomial 33, [8, 101, 27], ⟨278, true, (847/2000)⟩⟩]
def state25 : List Endpoint := [⟨278, true, (847/2000)⟩, ⟨125, true, (395091/1000000)⟩, ⟨249, true, (250983/500000)⟩, ⟨48, true, (76211/250000)⟩, ⟨34, true, (88641/250000)⟩, ⟨257, true, (58601/500000)⟩, ⟨46, true, (29711/250000)⟩, ⟨689, true, (29241/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨278, true, (847/2000)⟩, ⟨125, true, (395091/1000000)⟩, ⟨249, true, (250983/500000)⟩, ⟨48, true, (76211/250000)⟩, ⟨34, true, (88641/250000)⟩, ⟨257, true, (58601/500000)⟩, ⟨46, true, (29711/250000)⟩, ⟨689, true, (29241/200000)⟩, ⟨479, true, (54951/500000)⟩, ⟨267, true, (113681/500000)⟩, ⟨589, true, (118627/1000000)⟩, ⟨489, true, (118517/1000000)⟩, ⟨127, true, (184889/1000000)⟩, ⟨148, true, (21403/100000)⟩, ⟨247, true, (37383/125000)⟩, ⟨136, true, (139243/1000000)⟩, ⟨145, true, (326723/1000000)⟩, ⟨349, true, (183541/500000)⟩, ⟨347, true, (64327/200000)⟩, ⟨239, true, (275823/500000)⟩, ⟨234, true, (326571/1000000)⟩, ⟨69, true, (6014/15625)⟩, ⟨18, true, (85947/200000)⟩, ⟨15, true, (313211/1000000)⟩, ⟨39, true, (110339/200000)⟩, ⟨457, true, (140723/1000000)⟩, ⟨237, true, (182823/500000)⟩, ⟨347, false, (498309/1000000)⟩, ⟨467, true, (27127/200000)⟩, ⟨126, true, (11439/40000)⟩, ⟨17, true, (127211/1000000)⟩, ⟨16, true, (48747/200000)⟩, ⟨156, true, (37003/100000)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨137, true, (21289/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 32, 34, 35, 38, 39, 43, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 34, [9, 70, 52], ⟨269, true, (206681/500000)⟩⟩, ⟨.polynomial 37, [64, 63, 8], ⟨389, true, (66441/200000)⟩⟩, ⟨.polynomial 39, [60, 10, 55], ⟨149, true, (147951/500000)⟩⟩, ⟨.polynomial 58, [35, 41], ⟨146, true, (201183/1000000)⟩⟩, ⟨.polynomial 42, [24], ⟨123, true, (326571/1000000)⟩⟩, ⟨.polynomial 59, [28], ⟨13, true, (313211/1000000)⟩⟩, ⟨.polynomial 43, [22], ⟨134, false, (673277/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 63, 37, 88, 10, 67, 20], ⟨478, true, (141237/1000000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (141237/1000000)⟩, ⟨134, false, (673277/1000000)⟩, ⟨13, true, (313211/1000000)⟩, ⟨123, true, (326571/1000000)⟩, ⟨146, true, (201183/1000000)⟩, ⟨149, true, (147951/500000)⟩, ⟨389, true, (66441/200000)⟩, ⟨269, true, (206681/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [57, 62, 86, 39, 90, 24, 68], ⟨456, true, (35687/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 16, 30, 87, 95, 84, 28], ⟨236, true, (70917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [57, 77, 83, 0, 11, 75, 26], ⟨156, true, (92813/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [58, 78, 84, 1, 23, 47, 69], ⟨167, true, (127043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [58, 73, 82, 38, 14, 29], ⟨479, true, (109997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [59, 74, 83, 39, 82, 11], ⟨789, true, (129889/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [57, 68, 85, 43, 16, 11, 25], ⟨469, true, (36377/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [57, 22, 14, 86, 98, 37, 94], ⟨16, true, (251989/1000000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (251989/1000000)⟩, ⟨469, true, (36377/200000)⟩, ⟨789, true, (129889/1000000)⟩, ⟨479, true, (109997/1000000)⟩, ⟨167, true, (127043/1000000)⟩, ⟨156, true, (92813/250000)⟩, ⟨236, true, (70917/500000)⟩, ⟨456, true, (35687/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [58, 2, 86, 16, 99, 38, 95], ⟨17, true, (12877/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 13, 32, 84, 56, 54], ⟨169, false, (273937/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [45, 46, 82, 85, 104, 103, 51], ⟨26, true, (114937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [46, 47, 83, 86, 14, 93, 31], ⟨126, true, (288459/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [60, 74, 83, 35, 38, 78, 12], ⟨467, true, (33997/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [59, 77, 79, 46, 95, 22], ⟨127, true, (92471/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [60, 78, 80, 47, 63, 15], ⟨347, false, (124319/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [60, 76, 10, 81, 27, 17, 47], ⟨37, true, (184481/500000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (184481/500000)⟩, ⟨347, false, (124319/250000)⟩, ⟨127, true, (92471/500000)⟩, ⟨467, true, (33997/250000)⟩, ⟨126, true, (288459/1000000)⟩, ⟨26, true, (114937/1000000)⟩, ⟨169, false, (273937/500000)⟩, ⟨17, true, (12877/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [61, 77, 11, 82, 30, 8, 45], ⟨67, true, (203223/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [62, 78, 12, 83, 45, 20, 44], ⟨237, true, (92853/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [63, 79, 13, 84, 83, 80, 33], ⟨678, true, (103599/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 79, 80, 15, 43, 18, 86], ⟨457, true, (70559/500000)⟩⟩, ⟨.polynomial 0, [4, 105, 89], ⟨39, true, (277481/500000)⟩⟩, ⟨.polynomial 44, [110, 12, 85], ⟨15, true, (31477/100000)⟩⟩, ⟨.polynomial 45, [14, 108, 84], ⟨18, true, (437989/1000000)⟩⟩, ⟨.polynomial 46, [6, 108, 83], ⟨69, true, (389223/1000000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (389223/1000000)⟩, ⟨18, true, (437989/1000000)⟩, ⟨15, true, (31477/100000)⟩, ⟨39, true, (277481/500000)⟩, ⟨457, true, (70559/500000)⟩, ⟨678, true, (103599/1000000)⟩, ⟨237, true, (92853/250000)⟩, ⟨67, true, (203223/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨69, true, (389223/1000000)⟩, ⟨18, true, (437989/1000000)⟩, ⟨15, true, (31477/100000)⟩, ⟨39, true, (277481/500000)⟩, ⟨457, true, (70559/500000)⟩, ⟨678, true, (103599/1000000)⟩, ⟨237, true, (92853/250000)⟩, ⟨347, false, (124319/250000)⟩, ⟨127, true, (92471/500000)⟩, ⟨467, true, (33997/250000)⟩, ⟨126, true, (288459/1000000)⟩, ⟨26, true, (114937/1000000)⟩, ⟨17, true, (12877/100000)⟩, ⟨16, true, (251989/1000000)⟩, ⟨469, true, (36377/200000)⟩, ⟨789, true, (129889/1000000)⟩, ⟨479, true, (109997/1000000)⟩, ⟨156, true, (92813/250000)⟩, ⟨236, true, (70917/500000)⟩, ⟨134, false, (673277/1000000)⟩, ⟨146, true, (201183/1000000)⟩, ⟨389, true, (66441/200000)⟩, ⟨269, true, (206681/500000)⟩, ⟨257, true, (58601/500000)⟩, ⟨589, true, (118627/1000000)⟩, ⟨247, true, (37383/125000)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨137, true, (21289/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 25, 28, 30, 31, 37, 42, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 47, [18, 65, 60], ⟨234, true, (163917/500000)⟩⟩, ⟨.polynomial 48, [7, 64, 55], ⟨239, true, (139353/250000)⟩⟩, ⟨.polynomial 1, [27, 65, 18], ⟨249, true, (502061/1000000)⟩⟩, ⟨.polynomial 49, [26, 11, 52], ⟨125, true, (49393/125000)⟩⟩, ⟨.polynomial 50, [64, 61, 13], ⟨347, true, (80497/250000)⟩⟩, ⟨.polynomial 51, [65, 60, 19], ⟨349, true, (73577/200000)⟩⟩, ⟨.polynomial 53, [10, 57, 55], ⟨145, true, (163559/500000)⟩⟩, ⟨.polynomial 63, [58, 23, 53], ⟨149, true, (295997/1000000)⟩⟩]
def state30 : List Endpoint := [⟨149, true, (295997/1000000)⟩, ⟨145, true, (163559/500000)⟩, ⟨349, true, (73577/200000)⟩, ⟨347, true, (80497/250000)⟩, ⟨125, true, (49393/125000)⟩, ⟨249, true, (502061/1000000)⟩, ⟨239, true, (139353/250000)⟩, ⟨234, true, (163917/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 55, [69, 65, 68, 37, 15], ⟨136, true, (34883/250000)⟩⟩, ⟨.polynomial 56, [8, 60, 75, 4, 28], ⟨247, true, (300281/1000000)⟩⟩, ⟨.polynomial 3, [76, 63, 74, 3, 48], ⟨148, true, (107099/500000)⟩⟩, ⟨.polynomial 7, [77, 60, 7, 62, 42], ⟨127, true, (23119/125000)⟩⟩, ⟨.polynomial 10, [76, 36, 74, 65, 49], ⟨489, true, (118527/1000000)⟩⟩, ⟨.polynomial 12, [85, 0, 81, 65, 57], ⟨589, true, (118631/1000000)⟩⟩, ⟨.polynomial 64, [11, 68, 77, 8, 53], ⟨479, true, (110111/1000000)⟩⟩, ⟨.polynomial 61, [82, 15, 36, 26, 13, 85, 50], ⟨36, true, (14417/100000)⟩⟩]
def state31 : List Endpoint := [⟨36, true, (14417/100000)⟩, ⟨479, true, (110111/1000000)⟩, ⟨589, true, (118631/1000000)⟩, ⟨489, true, (118527/1000000)⟩, ⟨127, true, (23119/125000)⟩, ⟨148, true, (107099/500000)⟩, ⟨247, true, (300281/1000000)⟩, ⟨136, true, (34883/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 19, [61, 82, 79, 36, 38, 67, 46], ⟨267, true, (228663/1000000)⟩⟩, ⟨.polynomial 65, [95, 22, 23, 87, 43, 73, 44], ⟨268, true, (93243/1000000)⟩⟩, ⟨.polynomial 57, [10, 74, 46, 68, 12, 65, 37], ⟨689, true, (146801/1000000)⟩⟩, ⟨.polynomial 24, [96, 0, 84, 87, 30, 6, 54], ⟨46, true, (7437/62500)⟩⟩, ⟨.polynomial 25, [96, 35, 93, 82, 46, 6, 61], ⟨257, true, (58631/500000)⟩⟩, ⟨.polynomial 62, [5, 1, 81], ⟨34, true, (178081/500000)⟩⟩, ⟨.polynomial 27, [2, 92, 72], ⟨48, true, (9531/31250)⟩⟩, ⟨.polynomial 66, [88, 5, 73], ⟨248, true, (279243/1000000)⟩⟩]
def state32 : List Endpoint := [⟨248, true, (279243/1000000)⟩, ⟨48, true, (9531/31250)⟩, ⟨34, true, (178081/500000)⟩, ⟨257, true, (58631/500000)⟩, ⟨46, true, (7437/62500)⟩, ⟨689, true, (146801/1000000)⟩, ⟨268, true, (93243/1000000)⟩, ⟨267, true, (228663/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 31, [14, 87, 9], ⟨249, true, (15731/31250)⟩⟩, ⟨.polynomial 32, [4, 13, 74], ⟨125, true, (197607/500000)⟩⟩, ⟨.polynomial 33, [9, 8, 31], ⟨278, true, (85101/200000)⟩⟩, ⟨.polynomial 34, [10, 90, 72], ⟨269, true, (414663/1000000)⟩⟩, ⟨.polynomial 37, [84, 83, 9], ⟨389, true, (332801/1000000)⟩⟩, ⟨.polynomial 39, [80, 14, 75], ⟨149, true, (296111/1000000)⟩⟩, ⟨.polynomial 58, [47, 61], ⟨146, true, (201847/1000000)⟩⟩, ⟨.polynomial 42, [30], ⟨123, true, (163917/500000)⟩⟩]
def state33 : List Endpoint := [⟨123, true, (163917/500000)⟩, ⟨146, true, (201847/1000000)⟩, ⟨149, true, (296111/1000000)⟩, ⟨389, true, (332801/1000000)⟩, ⟨269, true, (414663/1000000)⟩, ⟨278, true, (85101/200000)⟩, ⟨125, true, (197607/500000)⟩, ⟨249, true, (15731/31250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 59, [34], ⟨13, true, (31477/100000)⟩⟩, ⟨.polynomial 43, [26], ⟨134, false, (336441/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [77, 83, 46, 107, 11, 87, 23], ⟨478, true, (141283/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [77, 82, 105, 48, 109, 28, 88], ⟨456, true, (71399/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [77, 17, 36, 106, 114, 103, 34], ⟨236, true, (8903/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [77, 97, 102, 0, 11, 95, 30], ⟨156, true, (18577/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [78, 98, 103, 1, 26, 67, 89], ⟨167, true, (127053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [78, 93, 102, 45, 14, 33], ⟨479, true, (110279/1000000)⟩⟩]
def state34 : List Endpoint := [⟨479, true, (110279/1000000)⟩, ⟨167, true, (127053/1000000)⟩, ⟨156, true, (18577/50000)⟩, ⟨236, true, (8903/62500)⟩, ⟨456, true, (71399/500000)⟩, ⟨478, true, (141283/1000000)⟩, ⟨134, false, (336441/500000)⟩, ⟨13, true, (31477/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [79, 94, 103, 46, 102, 11], ⟨789, true, (32491/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [77, 88, 23, 51, 16, 11, 28], ⟨469, true, (18213/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [77, 23, 14, 24, 117, 43, 113], ⟨16, true, (256399/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [78, 2, 106, 16, 118, 44, 114], ⟨17, true, (64823/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 13, 35, 104, 76, 74], ⟨169, false, (34231/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [52, 54, 102, 105, 123, 122, 71], ⟨26, true, (57491/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [53, 55, 103, 106, 14, 112, 34], ⟨126, true, (144577/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [80, 94, 103, 38, 42, 98, 12], ⟨467, true, (13607/100000)⟩⟩]
def state35 : List Endpoint := [⟨467, true, (13607/100000)⟩, ⟨126, true, (144577/500000)⟩, ⟨26, true, (57491/500000)⟩, ⟨169, false, (34231/62500)⟩, ⟨17, true, (64823/500000)⟩, ⟨16, true, (256399/1000000)⟩, ⟨469, true, (18213/100000)⟩, ⟨789, true, (32491/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨467, true, (13607/100000)⟩, ⟨126, true, (144577/500000)⟩, ⟨26, true, (57491/500000)⟩, ⟨169, false, (34231/62500)⟩, ⟨17, true, (64823/500000)⟩, ⟨16, true, (256399/1000000)⟩, ⟨469, true, (18213/100000)⟩, ⟨789, true, (32491/250000)⟩, ⟨479, true, (110279/1000000)⟩, ⟨167, true, (127053/1000000)⟩, ⟨156, true, (18577/50000)⟩, ⟨236, true, (8903/62500)⟩, ⟨456, true, (71399/500000)⟩, ⟨134, false, (336441/500000)⟩, ⟨13, true, (31477/100000)⟩, ⟨123, true, (163917/500000)⟩, ⟨146, true, (201847/1000000)⟩, ⟨389, true, (332801/1000000)⟩, ⟨269, true, (414663/1000000)⟩, ⟨125, true, (197607/500000)⟩, ⟨248, true, (279243/1000000)⟩, ⟨34, true, (178081/500000)⟩, ⟨257, true, (58631/500000)⟩, ⟨46, true, (7437/62500)⟩, ⟨689, true, (146801/1000000)⟩, ⟨589, true, (118631/1000000)⟩, ⟨247, true, (300281/1000000)⟩, ⟨145, true, (163559/500000)⟩, ⟨239, true, (139353/250000)⟩, ⟨234, true, (163917/500000)⟩, ⟨69, true, (389223/1000000)⟩, ⟨39, true, (277481/500000)⟩, ⟨457, true, (70559/500000)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨137, true, (21289/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22, 24, 26, 27, 28, 29, 34, 38, 41, 46, 47, 48, 51, 52, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [38, 56, 58, 32, 72, 19], ⟨127, true, (92483/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [39, 57, 59, 33, 42, 14], ⟨347, false, (497039/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [39, 55, 10, 60, 23, 16, 33], ⟨37, true, (370869/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [40, 56, 11, 61, 26, 8, 33], ⟨67, true, (205291/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [41, 57, 12, 62, 33, 19, 32], ⟨237, true, (93393/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [42, 58, 13, 63, 62, 59, 29], ⟨678, true, (51859/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 58, 59, 15, 33, 18, 65], ⟨457, true, (141209/1000000)⟩⟩, ⟨.polynomial 0, [4, 82, 68], ⟨39, true, (556869/1000000)⟩⟩]
def state36 : List Endpoint := [⟨39, true, (556869/1000000)⟩, ⟨457, true, (141209/1000000)⟩, ⟨678, true, (51859/500000)⟩, ⟨237, true, (93393/250000)⟩, ⟨67, true, (205291/1000000)⟩, ⟨37, true, (370869/1000000)⟩, ⟨347, false, (497039/1000000)⟩, ⟨127, true, (92483/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [87, 12, 64], ⟨15, true, (157823/500000)⟩⟩, ⟨.polynomial 45, [14, 85, 63], ⟨18, true, (442399/1000000)⟩⟩, ⟨.polynomial 46, [6, 85, 62], ⟨69, true, (391291/1000000)⟩⟩, ⟨.polynomial 47, [22, 82, 78], ⟨234, true, (5132/15625)⟩⟩, ⟨.polynomial 48, [7, 82, 73], ⟨239, true, (139893/250000)⟩⟩, ⟨.polynomial 1, [39, 83, 21], ⟨249, true, (12589/25000)⟩⟩, ⟨.polynomial 49, [36, 13, 70], ⟨125, true, (98807/250000)⟩⟩, ⟨.polynomial 50, [82, 79, 15], ⟨347, true, (32207/100000)⟩⟩]
def state37 : List Endpoint := [⟨347, true, (32207/100000)⟩, ⟨125, true, (98807/250000)⟩, ⟨249, true, (12589/25000)⟩, ⟨239, true, (139893/250000)⟩, ⟨234, true, (5132/15625)⟩, ⟨69, true, (391291/1000000)⟩, ⟨18, true, (442399/1000000)⟩, ⟨15, true, (157823/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [83, 78, 22], ⟨349, true, (36813/100000)⟩⟩, ⟨.polynomial 53, [10, 75, 73], ⟨145, true, (327209/1000000)⟩⟩, ⟨.polynomial 63, [76, 26, 71], ⟨149, true, (296279/1000000)⟩⟩, ⟨.polynomial 55, [87, 83, 86, 55, 17], ⟨136, true, (139599/1000000)⟩⟩, ⟨.polynomial 56, [8, 78, 92, 4, 33], ⟨247, true, (300607/1000000)⟩⟩, ⟨.polynomial 3, [93, 81, 41, 3, 66], ⟨148, true, (107179/500000)⟩⟩, ⟨.polynomial 7, [94, 78, 7, 80, 60], ⟨127, true, (184969/1000000)⟩⟩, ⟨.polynomial 10, [43, 48, 92, 83, 67], ⟨489, true, (118563/1000000)⟩⟩]
def state38 : List Endpoint := [⟨489, true, (118563/1000000)⟩, ⟨127, true, (184969/1000000)⟩, ⟨148, true, (107179/500000)⟩, ⟨247, true, (300607/1000000)⟩, ⟨136, true, (139599/1000000)⟩, ⟨149, true, (296279/1000000)⟩, ⟨145, true, (327209/1000000)⟩, ⟨349, true, (36813/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 12, [102, 0, 98, 83, 75], ⟨589, true, (118643/1000000)⟩⟩, ⟨.polynomial 64, [11, 86, 95, 8, 71], ⟨479, true, (110331/1000000)⟩⟩, ⟨.polynomial 61, [99, 15, 43, 28, 13, 102, 68], ⟨36, true, (28943/200000)⟩⟩, ⟨.polynomial 19, [79, 99, 97, 43, 45, 85, 64], ⟨267, true, (45811/200000)⟩⟩, ⟨.polynomial 65, [112, 22, 23, 104, 61, 91, 62], ⟨268, true, (23399/250000)⟩⟩, ⟨.polynomial 57, [10, 92, 64, 86, 12, 83, 42], ⟨689, true, (1837/12500)⟩⟩, ⟨.polynomial 24, [113, 0, 101, 104, 32, 6, 72], ⟨46, true, (23807/200000)⟩⟩, ⟨.polynomial 25, [113, 38, 110, 100, 64, 6, 79], ⟨257, true, (117279/1000000)⟩⟩]
def state39 : List Endpoint := [⟨257, true, (117279/1000000)⟩, ⟨46, true, (23807/200000)⟩, ⟨689, true, (1837/12500)⟩, ⟨268, true, (23399/250000)⟩, ⟨267, true, (45811/200000)⟩, ⟨36, true, (28943/200000)⟩, ⟨479, true, (110331/1000000)⟩, ⟨589, true, (118643/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨257, true, (117279/1000000)⟩, ⟨46, true, (23807/200000)⟩, ⟨689, true, (1837/12500)⟩, ⟨268, true, (23399/250000)⟩, ⟨267, true, (45811/200000)⟩, ⟨36, true, (28943/200000)⟩, ⟨479, true, (110331/1000000)⟩, ⟨589, true, (118643/1000000)⟩, ⟨489, true, (118563/1000000)⟩, ⟨127, true, (184969/1000000)⟩, ⟨148, true, (107179/500000)⟩, ⟨247, true, (300607/1000000)⟩, ⟨136, true, (139599/1000000)⟩, ⟨145, true, (327209/1000000)⟩, ⟨349, true, (36813/100000)⟩, ⟨347, true, (32207/100000)⟩, ⟨239, true, (139893/250000)⟩, ⟨234, true, (5132/15625)⟩, ⟨69, true, (391291/1000000)⟩, ⟨18, true, (442399/1000000)⟩, ⟨15, true, (157823/500000)⟩, ⟨39, true, (556869/1000000)⟩, ⟨457, true, (141209/1000000)⟩, ⟨678, true, (51859/500000)⟩, ⟨237, true, (93393/250000)⟩, ⟨347, false, (497039/1000000)⟩, ⟨467, true, (13607/100000)⟩, ⟨126, true, (144577/500000)⟩, ⟨17, true, (64823/500000)⟩, ⟨16, true, (256399/1000000)⟩, ⟨156, true, (18577/50000)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨137, true, (21289/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 33, 36, 37, 42, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 62, [5, 1, 65], ⟨34, true, (1427/4000)⟩⟩, ⟨.polynomial 27, [2, 75, 56], ⟨48, true, (61007/200000)⟩⟩, ⟨.polynomial 66, [71, 5, 57], ⟨248, true, (69899/250000)⟩⟩, ⟨.polynomial 31, [14, 71, 9], ⟨249, true, (251969/500000)⟩⟩, ⟨.polynomial 32, [4, 13, 58], ⟨125, true, (24703/62500)⟩⟩, ⟨.polynomial 33, [9, 8, 28], ⟨278, true, (426369/1000000)⟩⟩, ⟨.polynomial 34, [10, 74, 56], ⟨269, true, (83011/200000)⟩⟩, ⟨.polynomial 37, [68, 67, 9], ⟨389, true, (2081/6250)⟩⟩]
def state40 : List Endpoint := [⟨389, true, (2081/6250)⟩, ⟨269, true, (83011/200000)⟩, ⟨278, true, (426369/1000000)⟩, ⟨125, true, (24703/62500)⟩, ⟨249, true, (251969/500000)⟩, ⟨248, true, (69899/250000)⟩, ⟨48, true, (61007/200000)⟩, ⟨34, true, (1427/4000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 39, [64, 14, 59], ⟨149, true, (296331/1000000)⟩⟩, ⟨.polynomial 58, [39, 45], ⟨146, true, (50501/250000)⟩⟩, ⟨.polynomial 42, [27], ⟨123, true, (5132/15625)⟩⟩, ⟨.polynomial 59, [31], ⟨13, true, (157823/500000)⟩⟩, ⟨.polynomial 43, [25], ⟨134, false, (672791/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [61, 67, 41, 90, 11, 71, 23], ⟨478, true, (141313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [61, 66, 88, 43, 92, 27, 72], ⟨456, true, (142809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 17, 33, 89, 97, 86, 31], ⟨236, true, (71339/500000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (71339/500000)⟩, ⟨456, true, (142809/1000000)⟩, ⟨478, true, (141313/1000000)⟩, ⟨134, false, (672791/1000000)⟩, ⟨13, true, (157823/500000)⟩, ⟨123, true, (5132/15625)⟩, ⟨146, true, (50501/250000)⟩, ⟨149, true, (296331/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [61, 81, 85, 0, 11, 79, 29], ⟨156, true, (371607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [62, 82, 86, 1, 26, 51, 73], ⟨167, true, (25411/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [62, 77, 86, 42, 14, 32], ⟨479, true, (110379/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [63, 78, 87, 43, 86, 11], ⟨789, true, (2031/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [61, 72, 23, 47, 16, 11, 28], ⟨469, true, (182321/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [61, 23, 14, 24, 100, 40, 96], ⟨16, true, (64661/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [62, 2, 90, 16, 101, 41, 97], ⟨17, true, (26023/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 13, 35, 88, 60, 58], ⟨169, false, (273827/500000)⟩⟩]
def state42 : List Endpoint := [⟨169, false, (273827/500000)⟩, ⟨17, true, (26023/200000)⟩, ⟨16, true, (64661/250000)⟩, ⟨469, true, (182321/1000000)⟩, ⟨789, true, (2031/15625)⟩, ⟨479, true, (110379/1000000)⟩, ⟨167, true, (25411/200000)⟩, ⟨156, true, (371607/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [49, 50, 86, 89, 106, 105, 55], ⟨26, true, (114993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [50, 51, 87, 90, 14, 95, 34], ⟨126, true, (72351/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [64, 78, 87, 38, 41, 82, 12], ⟨467, true, (136093/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [63, 81, 83, 49, 97, 22], ⟨127, true, (184973/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [64, 82, 84, 50, 67, 15], ⟨347, false, (62123/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [64, 80, 10, 85, 28, 17, 50], ⟨37, true, (371893/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [65, 81, 11, 86, 31, 8, 48], ⟨67, true, (12893/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [66, 82, 12, 87, 48, 20, 47], ⟨237, true, (187247/500000)⟩⟩]
def state43 : List Endpoint := [⟨237, true, (187247/500000)⟩, ⟨67, true, (12893/62500)⟩, ⟨37, true, (371893/1000000)⟩, ⟨347, false, (62123/125000)⟩, ⟨127, true, (184973/1000000)⟩, ⟨467, true, (136093/1000000)⟩, ⟨126, true, (72351/250000)⟩, ⟨26, true, (114993/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨237, true, (187247/500000)⟩, ⟨67, true, (12893/62500)⟩, ⟨37, true, (371893/1000000)⟩, ⟨347, false, (62123/125000)⟩, ⟨127, true, (184973/1000000)⟩, ⟨467, true, (136093/1000000)⟩, ⟨126, true, (72351/250000)⟩, ⟨26, true, (114993/1000000)⟩, ⟨169, false, (273827/500000)⟩, ⟨17, true, (26023/200000)⟩, ⟨16, true, (64661/250000)⟩, ⟨469, true, (182321/1000000)⟩, ⟨789, true, (2031/15625)⟩, ⟨479, true, (110379/1000000)⟩, ⟨167, true, (25411/200000)⟩, ⟨156, true, (371607/1000000)⟩, ⟨236, true, (71339/500000)⟩, ⟨456, true, (142809/1000000)⟩, ⟨134, false, (672791/1000000)⟩, ⟨146, true, (50501/250000)⟩, ⟨389, true, (2081/6250)⟩, ⟨269, true, (83011/200000)⟩, ⟨248, true, (69899/250000)⟩, ⟨257, true, (117279/1000000)⟩, ⟨689, true, (1837/12500)⟩, ⟨589, true, (118643/1000000)⟩, ⟨247, true, (300607/1000000)⟩, ⟨145, true, (327209/1000000)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨137, true, (21289/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 24, 25, 29, 32, 34, 39, 43, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [32, 48, 13, 53, 52, 49, 24], ⟨678, true, (83/800)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 48, 49, 15, 28, 18, 55], ⟨457, true, (14123/100000)⟩⟩, ⟨.polynomial 0, [4, 72, 58], ⟨39, true, (557893/1000000)⟩⟩, ⟨.polynomial 44, [77, 12, 54], ⟨15, true, (63223/200000)⟩⟩, ⟨.polynomial 45, [14, 75, 53], ⟨18, true, (111161/250000)⟩⟩, ⟨.polynomial 46, [6, 75, 52], ⟨69, true, (12259/31250)⟩⟩, ⟨.polynomial 47, [22, 72, 68], ⟨234, true, (164339/500000)⟩⟩, ⟨.polynomial 48, [7, 72, 63], ⟨239, true, (280247/500000)⟩⟩]
def state44 : List Endpoint := [⟨239, true, (280247/500000)⟩, ⟨234, true, (164339/500000)⟩, ⟨69, true, (12259/31250)⟩, ⟨18, true, (111161/250000)⟩, ⟨15, true, (63223/200000)⟩, ⟨39, true, (557893/1000000)⟩, ⟨457, true, (14123/100000)⟩, ⟨678, true, (83/800)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 1, [34, 73, 21], ⟨249, true, (251993/500000)⟩⟩, ⟨.polynomial 49, [32, 13, 60], ⟨125, true, (98813/250000)⟩⟩, ⟨.polynomial 50, [72, 69, 15], ⟨347, true, (322093/1000000)⟩⟩, ⟨.polynomial 51, [73, 68, 22], ⟨349, true, (368321/1000000)⟩⟩, ⟨.polynomial 53, [10, 65, 63], ⟨145, true, (32723/100000)⟩⟩, ⟨.polynomial 63, [66, 26, 61], ⟨149, true, (296379/1000000)⟩⟩, ⟨.polynomial 55, [77, 73, 76, 45, 17], ⟨136, true, (69807/500000)⟩⟩, ⟨.polynomial 56, [8, 68, 82, 4, 33], ⟨247, true, (150349/500000)⟩⟩]
def state45 : List Endpoint := [⟨247, true, (150349/500000)⟩, ⟨136, true, (69807/500000)⟩, ⟨149, true, (296379/1000000)⟩, ⟨145, true, (32723/100000)⟩, ⟨349, true, (368321/1000000)⟩, ⟨347, true, (322093/1000000)⟩, ⟨125, true, (98813/250000)⟩, ⟨249, true, (251993/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 3, [83, 71, 38, 3, 56], ⟨148, true, (107271/500000)⟩⟩, ⟨.polynomial 7, [84, 68, 7, 70, 50], ⟨127, true, (92487/500000)⟩⟩, ⟨.polynomial 10, [40, 43, 82, 73, 57], ⟨489, true, (59309/500000)⟩⟩, ⟨.polynomial 12, [92, 0, 88, 73, 65], ⟨589, true, (59331/500000)⟩⟩, ⟨.polynomial 64, [11, 76, 85, 8, 61], ⟨479, true, (110409/1000000)⟩⟩, ⟨.polynomial 61, [89, 15, 41, 28, 13, 92, 58], ⟨36, true, (9059/62500)⟩⟩, ⟨.polynomial 19, [69, 89, 87, 41, 43, 75, 54], ⟨267, true, (57291/250000)⟩⟩, ⟨.polynomial 65, [102, 22, 23, 94, 51, 81, 52], ⟨268, true, (5859/62500)⟩⟩]
def state46 : List Endpoint := [⟨268, true, (5859/62500)⟩, ⟨267, true, (57291/250000)⟩, ⟨36, true, (9059/62500)⟩, ⟨479, true, (110409/1000000)⟩, ⟨589, true, (59331/500000)⟩, ⟨489, true, (59309/500000)⟩, ⟨127, true, (92487/500000)⟩, ⟨148, true, (107271/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 57, [10, 82, 54, 76, 12, 73, 42], ⟨689, true, (7351/50000)⟩⟩, ⟨.polynomial 24, [103, 0, 91, 94, 32, 6, 62], ⟨46, true, (7441/62500)⟩⟩, ⟨.polynomial 25, [103, 38, 100, 90, 54, 6, 69], ⟨257, true, (58643/500000)⟩⟩, ⟨.polynomial 62, [5, 1, 89], ⟨34, true, (357/1000)⟩⟩, ⟨.polynomial 27, [2, 99, 80], ⟨48, true, (9533/31250)⟩⟩, ⟨.polynomial 66, [95, 5, 81], ⟨248, true, (4371/15625)⟩⟩, ⟨.polynomial 31, [14, 95, 9], ⟨249, true, (504107/1000000)⟩⟩, ⟨.polynomial 32, [4, 13, 82], ⟨125, true, (19763/50000)⟩⟩]
def state47 : List Endpoint := [⟨125, true, (19763/50000)⟩, ⟨249, true, (504107/1000000)⟩, ⟨248, true, (4371/15625)⟩, ⟨48, true, (9533/31250)⟩, ⟨34, true, (357/1000)⟩, ⟨257, true, (58643/500000)⟩, ⟨46, true, (7441/62500)⟩, ⟨689, true, (7351/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 33, [9, 8, 31], ⟨278, true, (213329/500000)⟩⟩, ⟨.polynomial 34, [10, 98, 80], ⟨269, true, (103791/250000)⟩⟩, ⟨.polynomial 37, [92, 91, 9], ⟨389, true, (16651/50000)⟩⟩, ⟨.polynomial 39, [88, 14, 83], ⟨149, true, (296409/1000000)⟩⟩, ⟨.polynomial 58, [51, 69], ⟨146, true, (5051/25000)⟩⟩, ⟨.polynomial 42, [30], ⟨123, true, (164339/500000)⟩⟩, ⟨.polynomial 59, [34], ⟨13, true, (63223/200000)⟩⟩, ⟨.polynomial 43, [26], ⟨134, false, (67277/100000)⟩⟩]
def state48 : List Endpoint := [⟨134, false, (67277/100000)⟩, ⟨13, true, (63223/200000)⟩, ⟨123, true, (164339/500000)⟩, ⟨146, true, (5051/25000)⟩, ⟨149, true, (296409/1000000)⟩, ⟨389, true, (16651/50000)⟩, ⟨269, true, (103791/250000)⟩, ⟨278, true, (213329/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [85, 91, 49, 114, 11, 95, 23], ⟨478, true, (70671/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [85, 90, 112, 51, 116, 28, 96], ⟨456, true, (142811/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [85, 17, 36, 113, 121, 110, 34], ⟨236, true, (17847/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [85, 105, 109, 0, 11, 103, 30], ⟨156, true, (46453/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [86, 106, 110, 1, 26, 75, 97], ⟨167, true, (7941/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [86, 101, 110, 45, 14, 33], ⟨479, true, (4417/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [87, 102, 111, 46, 110, 11], ⟨789, true, (16249/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [85, 96, 23, 53, 16, 11, 28], ⟨469, true, (182423/1000000)⟩⟩]
def state49 : List Endpoint := [⟨469, true, (182423/1000000)⟩, ⟨789, true, (16249/125000)⟩, ⟨479, true, (4417/40000)⟩, ⟨167, true, (7941/62500)⟩, ⟨156, true, (46453/125000)⟩, ⟨236, true, (17847/125000)⟩, ⟨456, true, (142811/1000000)⟩, ⟨478, true, (70671/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨469, true, (182423/1000000)⟩, ⟨789, true, (16249/125000)⟩, ⟨479, true, (4417/40000)⟩, ⟨167, true, (7941/62500)⟩, ⟨156, true, (46453/125000)⟩, ⟨236, true, (17847/125000)⟩, ⟨456, true, (142811/1000000)⟩, ⟨478, true, (70671/500000)⟩, ⟨134, false, (67277/100000)⟩, ⟨13, true, (63223/200000)⟩, ⟨123, true, (164339/500000)⟩, ⟨146, true, (5051/25000)⟩, ⟨389, true, (16651/50000)⟩, ⟨269, true, (103791/250000)⟩, ⟨278, true, (213329/500000)⟩, ⟨125, true, (19763/50000)⟩, ⟨248, true, (4371/15625)⟩, ⟨34, true, (357/1000)⟩, ⟨257, true, (58643/500000)⟩, ⟨46, true, (7441/62500)⟩, ⟨689, true, (7351/50000)⟩, ⟨268, true, (5859/62500)⟩, ⟨589, true, (59331/500000)⟩, ⟨127, true, (92487/500000)⟩, ⟨247, true, (150349/500000)⟩, ⟨136, true, (69807/500000)⟩, ⟨145, true, (32723/100000)⟩, ⟨347, true, (322093/1000000)⟩, ⟨239, true, (280247/500000)⟩, ⟨234, true, (164339/500000)⟩, ⟨69, true, (12259/31250)⟩, ⟨18, true, (111161/250000)⟩, ⟨39, true, (557893/1000000)⟩, ⟨457, true, (14123/100000)⟩, ⟨347, false, (62123/125000)⟩, ⟨467, true, (136093/1000000)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨137, true, (21289/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨345, false, (231570765251/500000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 28, 30, 32, 33, 35, 37, 40, 41, 42, 43, 45, 46, 51, 53, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [45, 20, 13, 21, 84, 31, 80], ⟨16, true, (32469/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [46, 2, 74, 15, 85, 32, 81], ⟨17, true, (130353/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 13, 27, 72, 44, 42], ⟨169, false, (109529/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [37, 38, 70, 73, 90, 89, 39], ⟨26, true, (22999/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [38, 39, 71, 74, 14, 79, 27], ⟨126, true, (18093/62500)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [48, 62, 71, 30, 32, 66, 12], ⟨467, true, (17013/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [47, 65, 67, 39, 81, 21], ⟨127, true, (7399/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [48, 66, 68, 40, 51, 15], ⟨347, false, (496971/1000000)⟩⟩]
def state50 : List Endpoint := [⟨347, false, (496971/1000000)⟩, ⟨127, true, (7399/40000)⟩, ⟨467, true, (17013/125000)⟩, ⟨126, true, (18093/62500)⟩, ⟨26, true, (22999/200000)⟩, ⟨169, false, (109529/200000)⟩, ⟨17, true, (130353/1000000)⟩, ⟨16, true, (32469/125000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [48, 64, 10, 69, 25, 17, 40], ⟨37, true, (372429/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [49, 65, 11, 70, 28, 8, 39], ⟨67, true, (103387/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [50, 66, 12, 71, 39, 20, 38], ⟨237, true, (187431/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [51, 67, 13, 72, 71, 68, 31], ⟨678, true, (51881/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 67, 68, 15, 38, 18, 74], ⟨457, true, (28247/200000)⟩⟩, ⟨.polynomial 0, [4, 91, 77], ⟨39, true, (558429/1000000)⟩⟩, ⟨.polynomial 44, [96, 12, 73], ⟨15, true, (316353/1000000)⟩⟩, ⟨.polynomial 45, [14, 94, 72], ⟨18, true, (55719/125000)⟩⟩]
def state51 : List Endpoint := [⟨18, true, (55719/125000)⟩, ⟨15, true, (316353/1000000)⟩, ⟨39, true, (558429/1000000)⟩, ⟨457, true, (28247/200000)⟩, ⟨678, true, (51881/500000)⟩, ⟨237, true, (187431/500000)⟩, ⟨67, true, (103387/500000)⟩, ⟨37, true, (372429/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 46, [6, 94, 71], ⟨69, true, (196387/500000)⟩⟩, ⟨.polynomial 47, [22, 91, 87], ⟨234, true, (41097/125000)⟩⟩, ⟨.polynomial 48, [7, 91, 82], ⟨239, true, (280431/500000)⟩⟩, ⟨.polynomial 1, [43, 92, 21], ⟨249, true, (504123/1000000)⟩⟩, ⟨.polynomial 49, [38, 13, 79], ⟨125, true, (395261/1000000)⟩⟩, ⟨.polynomial 50, [91, 88, 15], ⟨347, true, (40263/125000)⟩⟩, ⟨.polynomial 51, [92, 87, 22], ⟨349, true, (368423/1000000)⟩⟩, ⟨.polynomial 53, [10, 84, 82], ⟨145, true, (65447/200000)⟩⟩]
def state52 : List Endpoint := [⟨145, true, (65447/200000)⟩, ⟨349, true, (368423/1000000)⟩, ⟨347, true, (40263/125000)⟩, ⟨125, true, (395261/1000000)⟩, ⟨249, true, (504123/1000000)⟩, ⟨239, true, (280431/500000)⟩, ⟨234, true, (41097/125000)⟩, ⟨69, true, (196387/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨145, true, (65447/200000)⟩, ⟨349, true, (368423/1000000)⟩, ⟨347, true, (40263/125000)⟩, ⟨125, true, (395261/1000000)⟩, ⟨249, true, (504123/1000000)⟩, ⟨239, true, (280431/500000)⟩, ⟨234, true, (41097/125000)⟩, ⟨69, true, (196387/500000)⟩, ⟨18, true, (55719/125000)⟩, ⟨15, true, (316353/1000000)⟩, ⟨39, true, (558429/1000000)⟩, ⟨678, true, (51881/500000)⟩, ⟨237, true, (187431/500000)⟩, ⟨347, false, (496971/1000000)⟩, ⟨467, true, (17013/125000)⟩, ⟨126, true, (18093/62500)⟩, ⟨26, true, (22999/200000)⟩, ⟨17, true, (130353/1000000)⟩, ⟨16, true, (32469/125000)⟩, ⟨789, true, (16249/125000)⟩, ⟨479, true, (4417/40000)⟩, ⟨156, true, (46453/125000)⟩, ⟨134, false, (67277/100000)⟩, ⟨146, true, (5051/25000)⟩, ⟨389, true, (16651/50000)⟩, ⟨269, true, (103791/250000)⟩, ⟨248, true, (4371/15625)⟩, ⟨589, true, (59331/500000)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨137, true, (21289/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨245, false, (51373757/78125000)⟩, ⟨239, false, (367379/500000)⟩, ⟨234, false, (144636010163/250000000000)⟩, ⟨89, false, (873443/1000000)⟩, ⟨18, false, (746871/1000000)⟩, ⟨15, false, (64176384417/100000000000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (133842885969/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (1333/2500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25880357783/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5507259447/31250000000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 19, 20, 22, 23, 25, 26, 28, 32, 35, 36, 37, 40, 46, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 63, [52, 20, 47], ⟨149, true, (11857/40000)⟩⟩, ⟨.polynomial 55, [63, 59, 62, 32, 14], ⟨136, true, (69809/500000)⟩⟩, ⟨.polynomial 56, [8, 54, 68, 4, 24], ⟨247, true, (300729/1000000)⟩⟩, ⟨.polynomial 3, [69, 57, 29, 3, 42], ⟨148, true, (107309/500000)⟩⟩, ⟨.polynomial 7, [70, 54, 7, 56, 37], ⟨127, true, (11561/62500)⟩⟩, ⟨.polynomial 10, [31, 32, 68, 59, 43], ⟨489, true, (59323/500000)⟩⟩, ⟨.polynomial 12, [78, 0, 74, 59, 51], ⟨589, true, (118671/1000000)⟩⟩, ⟨.polynomial 64, [11, 62, 71, 8, 47], ⟨479, true, (2761/25000)⟩⟩]
def state53 : List Endpoint := [⟨479, true, (2761/25000)⟩, ⟨589, true, (118671/1000000)⟩, ⟨489, true, (59323/500000)⟩, ⟨127, true, (11561/62500)⟩, ⟨148, true, (107309/500000)⟩, ⟨247, true, (300729/1000000)⟩, ⟨136, true, (69809/500000)⟩, ⟨149, true, (11857/40000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 61, [75, 15, 32, 24, 13, 78, 44], ⟨36, true, (145043/1000000)⟩⟩, ⟨.polynomial 19, [55, 75, 73, 32, 34, 61, 41], ⟨267, true, (229193/1000000)⟩⟩, ⟨.polynomial 65, [88, 21, 22, 80, 38, 67, 39], ⟨268, true, (93803/1000000)⟩⟩, ⟨.polynomial 57, [10, 68, 41, 62, 12, 59, 33], ⟨689, true, (29409/200000)⟩⟩, ⟨.polynomial 24, [89, 0, 77, 80, 28, 6, 48], ⟨46, true, (23813/200000)⟩⟩, ⟨.polynomial 25, [89, 32, 86, 76, 41, 6, 55], ⟨257, true, (117289/1000000)⟩⟩, ⟨.polynomial 62, [5, 1, 75], ⟨34, true, (89277/250000)⟩⟩, ⟨.polynomial 27, [2, 85, 66], ⟨48, true, (61013/200000)⟩⟩]
def state54 : List Endpoint := [⟨48, true, (61013/200000)⟩, ⟨34, true, (89277/250000)⟩, ⟨257, true, (117289/1000000)⟩, ⟨46, true, (23813/200000)⟩, ⟨689, true, (29409/200000)⟩, ⟨268, true, (93803/1000000)⟩, ⟨267, true, (229193/1000000)⟩, ⟨36, true, (145043/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 66, [81, 5, 67], ⟨248, true, (279803/1000000)⟩⟩, ⟨.polynomial 31, [14, 81, 9], ⟨249, true, (504169/1000000)⟩⟩, ⟨.polynomial 32, [4, 13, 68], ⟨125, true, (79053/200000)⟩⟩, ⟨.polynomial 33, [9, 8, 30], ⟨278, true, (213379/500000)⟩⟩, ⟨.polynomial 34, [10, 84, 66], ⟨269, true, (415193/1000000)⟩⟩, ⟨.polynomial 37, [78, 77, 9], ⟨389, true, (66609/200000)⟩⟩, ⟨.polynomial 39, [74, 14, 69], ⟨149, true, (7411/25000)⟩⟩, ⟨.polynomial 58, [44, 56], ⟨146, true, (4041/20000)⟩⟩]
def state55 : List Endpoint := [⟨146, true, (4041/20000)⟩, ⟨149, true, (7411/25000)⟩, ⟨389, true, (66609/200000)⟩, ⟨269, true, (415193/1000000)⟩, ⟨278, true, (213379/500000)⟩, ⟨125, true, (79053/200000)⟩, ⟨249, true, (504169/1000000)⟩, ⟨248, true, (279803/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 42, [30], ⟨123, true, (41097/125000)⟩⟩, ⟨.polynomial 59, [34], ⟨13, true, (316353/1000000)⟩⟩, ⟨.polynomial 43, [26], ⟨134, false, (134553/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [71, 77, 44, 100, 11, 81, 23], ⟨478, true, (28271/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [71, 76, 98, 46, 102, 28, 82], ⟨456, true, (35703/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [71, 17, 36, 99, 107, 96, 34], ⟨236, true, (28563/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [71, 91, 95, 0, 11, 89, 30], ⟨156, true, (92907/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [72, 92, 96, 1, 26, 62, 83], ⟨167, true, (127057/1000000)⟩⟩]
def state56 : List Endpoint := [⟨167, true, (127057/1000000)⟩, ⟨156, true, (92907/250000)⟩, ⟨236, true, (28563/200000)⟩, ⟨456, true, (35703/250000)⟩, ⟨478, true, (28271/200000)⟩, ⟨134, false, (134553/200000)⟩, ⟨13, true, (316353/1000000)⟩, ⟨123, true, (41097/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨167, true, (127057/1000000)⟩, ⟨156, true, (92907/250000)⟩, ⟨236, true, (28563/200000)⟩, ⟨456, true, (35703/250000)⟩, ⟨478, true, (28271/200000)⟩, ⟨134, false, (134553/200000)⟩, ⟨13, true, (316353/1000000)⟩, ⟨123, true, (41097/125000)⟩, ⟨146, true, (4041/20000)⟩, ⟨149, true, (7411/25000)⟩, ⟨389, true, (66609/200000)⟩, ⟨269, true, (415193/1000000)⟩, ⟨278, true, (213379/500000)⟩, ⟨249, true, (504169/1000000)⟩, ⟨248, true, (279803/1000000)⟩, ⟨34, true, (89277/250000)⟩, ⟨46, true, (23813/200000)⟩, ⟨689, true, (29409/200000)⟩, ⟨268, true, (93803/1000000)⟩, ⟨589, true, (118671/1000000)⟩, ⟨489, true, (59323/500000)⟩, ⟨127, true, (11561/62500)⟩, ⟨247, true, (300729/1000000)⟩, ⟨136, true, (69809/500000)⟩, ⟨145, true, (65447/200000)⟩, ⟨349, true, (368423/1000000)⟩, ⟨347, true, (40263/125000)⟩, ⟨239, true, (280431/500000)⟩, ⟨234, true, (41097/125000)⟩, ⟨69, true, (196387/500000)⟩, ⟨18, true, (55719/125000)⟩, ⟨39, true, (558429/1000000)⟩, ⟨237, true, (187431/500000)⟩, ⟨347, false, (496971/1000000)⟩, ⟨467, true, (17013/125000)⟩, ⟨126, true, (18093/62500)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨139, false, (861248723/1250000000)⟩, ⟨138, false, (650859329291/1000000000000)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨239, false, (367379/500000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 21, 25, 26, 27, 29, 30, 32, 33, 34, 37, 38, 39, 40, 42, 44, 45, 46, 47, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [46, 57, 64, 32, 13, 25], ⟨479, true, (22089/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [47, 58, 65, 33, 64, 11], ⟨789, true, (25999/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [46, 52, 20, 37, 15, 11, 22], ⟨469, true, (45617/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [46, 20, 14, 21, 77, 33, 74], ⟨16, true, (260289/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [47, 2, 68, 16, 78, 34, 75], ⟨17, true, (130471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 13, 28, 67, 46, 44], ⟨169, false, (547643/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [39, 40, 66, 68, 82, 81, 42], ⟨26, true, (28749/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [40, 41, 67, 69, 14, 73, 28], ⟨126, true, (144761/500000)⟩⟩]
def state57 : List Endpoint := [⟨126, true, (144761/500000)⟩, ⟨26, true, (28749/250000)⟩, ⟨169, false, (547643/1000000)⟩, ⟨17, true, (130471/1000000)⟩, ⟨16, true, (260289/1000000)⟩, ⟨469, true, (45617/250000)⟩, ⟨789, true, (25999/200000)⟩, ⟨479, true, (22089/200000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [50, 58, 67, 31, 34, 62, 12], ⟨467, true, (136109/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [48, 58, 8, 63, 24, 15, 40], ⟨37, true, (372701/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [49, 59, 9, 64, 26, 6, 39], ⟨67, true, (207009/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [50, 60, 10, 65, 39, 18, 38], ⟨237, true, (187507/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [51, 61, 11, 66, 65, 62, 29], ⟨678, true, (103767/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 61, 62, 13, 37, 16, 68], ⟨457, true, (35309/250000)⟩⟩, ⟨.polynomial 0, [4, 83, 71], ⟨39, true, (558701/1000000)⟩⟩, ⟨.polynomial 44, [88, 10, 67], ⟨15, true, (316471/1000000)⟩⟩]
def state58 : List Endpoint := [⟨15, true, (316471/1000000)⟩, ⟨39, true, (558701/1000000)⟩, ⟨457, true, (35309/250000)⟩, ⟨678, true, (103767/1000000)⟩, ⟨237, true, (187507/500000)⟩, ⟨67, true, (207009/1000000)⟩, ⟨37, true, (372701/1000000)⟩, ⟨467, true, (136109/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨15, true, (316471/1000000)⟩, ⟨39, true, (558701/1000000)⟩, ⟨457, true, (35309/250000)⟩, ⟨678, true, (103767/1000000)⟩, ⟨237, true, (187507/500000)⟩, ⟨67, true, (207009/1000000)⟩, ⟨467, true, (136109/1000000)⟩, ⟨126, true, (144761/500000)⟩, ⟨26, true, (28749/250000)⟩, ⟨16, true, (260289/1000000)⟩, ⟨469, true, (45617/250000)⟩, ⟨479, true, (22089/200000)⟩, ⟨156, true, (92907/250000)⟩, ⟨236, true, (28563/200000)⟩, ⟨134, false, (134553/200000)⟩, ⟨146, true, (4041/20000)⟩, ⟨389, true, (66609/200000)⟩, ⟨269, true, (415193/1000000)⟩, ⟨248, true, (279803/1000000)⟩, ⟨589, true, (118671/1000000)⟩, ⟨247, true, (300729/1000000)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨145, false, (1167/2500)⟩, ⟨289, false, (27359/31250)⟩, ⟨128, false, (25721388643/31250000000)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨239, false, (367379/500000)⟩, ⟨49, false, (25712845837/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 15, 17, 18, 21, 24, 26, 27, 30, 35, 38, 52, 53, 54, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 45, [9, 53, 33], ⟨18, true, (446289/1000000)⟩⟩, ⟨.polynomial 46, [6, 53, 32], ⟨69, true, (393009/1000000)⟩⟩, ⟨.polynomial 47, [15, 50, 47], ⟨234, true, (65763/200000)⟩⟩, ⟨.polynomial 48, [7, 50, 43], ⟨239, true, (280507/500000)⟩⟩, ⟨.polynomial 1, [24, 51, 15], ⟨249, true, (252087/500000)⟩⟩, ⟨.polynomial 50, [50, 48, 11], ⟨347, true, (322109/1000000)⟩⟩, ⟨.polynomial 51, [51, 47, 16], ⟨349, true, (92117/250000)⟩⟩, ⟨.polynomial 53, [9, 44, 42], ⟨145, true, (81809/250000)⟩⟩]
def state59 : List Endpoint := [⟨145, true, (81809/250000)⟩, ⟨349, true, (92117/250000)⟩, ⟨347, true, (322109/1000000)⟩, ⟨249, true, (252087/500000)⟩, ⟨239, true, (280507/500000)⟩, ⟨234, true, (65763/200000)⟩, ⟨69, true, (393009/1000000)⟩, ⟨18, true, (446289/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 63, [45, 19, 40], ⟨149, true, (59289/200000)⟩⟩, ⟨.polynomial 56, [6, 46, 58, 3, 23], ⟨247, true, (300741/1000000)⟩⟩, ⟨.polynomial 10, [28, 29, 56, 49, 38], ⟨489, true, (118657/1000000)⟩⟩, ⟨.polynomial 12, [66, 0, 62, 49, 41], ⟨589, true, (4747/40000)⟩⟩, ⟨.polynomial 64, [7, 52, 59, 5, 41], ⟨479, true, (27613/250000)⟩⟩, ⟨.polynomial 61, [63, 11, 29, 21, 9, 66, 39], ⟨36, true, (2267/15625)⟩⟩, ⟨.polynomial 19, [45, 63, 61, 29, 31, 51, 38], ⟨267, true, (229201/1000000)⟩⟩, ⟨.polynomial 65, [73, 18, 19, 68, 36, 57, 37], ⟨268, true, (93827/1000000)⟩⟩]
def state60 : List Endpoint := [⟨268, true, (93827/1000000)⟩, ⟨267, true, (229201/1000000)⟩, ⟨36, true, (2267/15625)⟩, ⟨479, true, (27613/250000)⟩, ⟨589, true, (4747/40000)⟩, ⟨489, true, (118657/1000000)⟩, ⟨247, true, (300741/1000000)⟩, ⟨149, true, (59289/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 57, [7, 58, 39, 52, 9, 49, 30], ⟨689, true, (29411/200000)⟩⟩, ⟨.polynomial 24, [74, 0, 65, 68, 25, 6, 43], ⟨46, true, (119069/1000000)⟩⟩, ⟨.polynomial 62, [4, 0, 63], ⟨34, true, (357157/1000000)⟩⟩, ⟨.polynomial 66, [67, 3, 55], ⟨248, true, (279827/1000000)⟩⟩, ⟨.polynomial 31, [10, 67, 7], ⟨249, true, (504193/1000000)⟩⟩, ⟨.polynomial 34, [6, 68, 52], ⟨269, true, (415201/1000000)⟩⟩, ⟨.polynomial 39, [59, 9, 54], ⟨149, true, (74113/250000)⟩⟩, ⟨.polynomial 58, [35, 48], ⟨146, true, (50513/250000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (50513/250000)⟩, ⟨149, true, (74113/250000)⟩, ⟨269, true, (415201/1000000)⟩, ⟨249, true, (504193/1000000)⟩, ⟨248, true, (279827/1000000)⟩, ⟨34, true, (357157/1000000)⟩, ⟨46, true, (119069/1000000)⟩, ⟨689, true, (29411/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 42, [21], ⟨123, true, (65763/200000)⟩⟩, ⟨.polynomial 59, [25], ⟨13, true, (316471/1000000)⟩⟩, ⟨.polynomial 43, [18], ⟨134, false, (168191/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [56, 67, 74, 31, 6, 20], ⟨479, true, (55227/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [55, 61, 12, 35, 7, 5, 17], ⟨469, true, (91243/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [55, 12, 7, 13, 85, 28, 83], ⟨16, true, (260547/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [54, 62, 2, 67, 11, 4, 31], ⟨37, true, (93209/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [55, 63, 3, 68, 28, 6, 27], ⟨237, true, (15003/40000)⟩⟩]
def state62 : List Endpoint := [⟨237, true, (15003/40000)⟩, ⟨37, true, (93209/250000)⟩, ⟨16, true, (260547/1000000)⟩, ⟨469, true, (91243/500000)⟩, ⟨479, true, (55227/500000)⟩, ⟨134, false, (168191/250000)⟩, ⟨13, true, (316471/1000000)⟩, ⟨123, true, (65763/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨237, true, (15003/40000)⟩, ⟨37, true, (93209/250000)⟩, ⟨16, true, (260547/1000000)⟩, ⟨469, true, (91243/500000)⟩, ⟨479, true, (55227/500000)⟩, ⟨134, false, (168191/250000)⟩, ⟨146, true, (50513/250000)⟩, ⟨269, true, (415201/1000000)⟩, ⟨248, true, (279827/1000000)⟩, ⟨689, true, (29411/200000)⟩, ⟨589, true, (4747/40000)⟩, ⟨247, true, (300741/1000000)⟩, ⟨26, true, (28749/250000)⟩, ⟨27, true, (25271/200000)⟩, ⟨37, false, (149949/250000)⟩, ⟨139, true, (39889/100000)⟩, ⟨149, false, (1167/2500)⟩, ⟨289, false, (27359/31250)⟩, ⟨258, false, (25742740553/31250000000)⟩, ⟨239, false, (367379/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1333/2500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5537154163/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 8, 10, 12, 15, 20, 22, 40, 53, 54, 55, 56, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [16, 21, 4, 26, 25, 22, 9], ⟨678, true, (103769/1000000)⟩⟩, ⟨.polynomial 0, [2, 40, 29], ⟨39, true, (139709/250000)⟩⟩, ⟨.polynomial 45, [4, 42, 24], ⟨18, true, (446547/1000000)⟩⟩, ⟨.polynomial 48, [3, 37, 31], ⟨239, true, (22443/40000)⟩⟩, ⟨.polynomial 1, [15, 38, 8], ⟨249, true, (100839/200000)⟩⟩, ⟨.polynomial 51, [37, 34, 8], ⟨349, true, (184243/500000)⟩⟩, ⟨.polynomial 63, [32, 10, 27], ⟨149, true, (148227/500000)⟩⟩, ⟨.polynomial 10, [15, 17, 40, 34, 25], ⟨489, true, (59331/500000)⟩⟩]
def state63 : List Endpoint := [⟨489, true, (59331/500000)⟩, ⟨149, true, (148227/500000)⟩, ⟨349, true, (184243/500000)⟩, ⟨249, true, (100839/200000)⟩, ⟨239, true, (22443/40000)⟩, ⟨18, true, (446547/1000000)⟩, ⟨39, true, (139709/250000)⟩, ⟨678, true, (103769/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 64, [3, 36, 42, 2, 27], ⟨479, true, (110457/1000000)⟩⟩, ⟨.polynomial 19, [29, 45, 43, 15, 16, 35, 25], ⟨267, true, (229203/1000000)⟩⟩, ⟨.polynomial 65, [55, 9, 10, 50, 23, 40, 24], ⟨268, true, (93837/1000000)⟩⟩, ⟨.polynomial 57, [4, 41, 26, 36, 5, 33, 16], ⟨689, true, (147059/1000000)⟩⟩, ⟨.polynomial 24, [56, 0, 47, 50, 24, 4, 29], ⟨46, true, (11907/100000)⟩⟩, ⟨.polynomial 27, [0, 53, 38], ⟨48, true, (30507/100000)⟩⟩, ⟨.polynomial 66, [49, 3, 39], ⟨248, true, (279837/1000000)⟩⟩, ⟨.polynomial 34, [5, 49, 35], ⟨269, true, (415203/1000000)⟩⟩]
def state64 : List Endpoint := [⟨269, true, (415203/1000000)⟩, ⟨248, true, (279837/1000000)⟩, ⟨48, true, (30507/100000)⟩, ⟨46, true, (11907/100000)⟩, ⟨689, true, (147059/1000000)⟩, ⟨268, true, (93837/1000000)⟩, ⟨267, true, (229203/1000000)⟩, ⟨479, true, (110457/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨269, true, (415203/1000000)⟩, ⟨248, true, (279837/1000000)⟩, ⟨48, true, (30507/100000)⟩, ⟨479, true, (110457/1000000)⟩, ⟨239, true, (22443/40000)⟩, ⟨18, true, (446547/1000000)⟩, ⟨39, true, (139709/250000)⟩, ⟨134, false, (168191/250000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 7, 12, 13, 14, 21, 37, 39, 40, 42, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 61] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 39, [11, 3, 8], ⟨149, true, (296457/1000000)⟩⟩]
def state65 : List Endpoint := [⟨149, true, (296457/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-139709/250000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-446547/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-22443/40000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279837/1000000),[])]
def factor8 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((168191/250000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-296457/1000000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-415203/1000000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-30507/100000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (139709/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((139709/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (446547/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((446547/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (22443/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((22443/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279837/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (168191/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((168191/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (296457/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((296457/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (415203/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((415203/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (30507/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((30507/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((32473/250000),(423581/1000000)), ((25127/200000),(280521/1000000)), ((68671/100000),(420759/500000)), ((537059/1000000),(71671/100000)), ((537017/1000000),(420759/500000)), ((576439/1000000),(870091/1000000)), ((270419/500000),(813669/1000000)), ((222893/1000000),(228807/500000)), ((43727/200000),(127287/250000)), ((324667/500000),(419157/500000)), ((873201/1000000),1), ((25979/200000),(24803/62500)), ((25127/200000),(520947/1000000)), ((852359/1000000),1)]

def box0 : Box := [((31643/250000),(426881/1000000)), ((3891/31250),(59639/200000)), ((22463/40000),(85927/100000)), ((1333/2500),(393697/500000)), ((8331/15625),(85927/100000)), ((573119/1000000),(218357/250000)), ((60843/125000),(418881/500000)), ((219557/1000000),(107051/200000)), ((88849/500000),(274673/500000)), ((78273/125000),(13221/15625)), ((794561/1000000),1), ((31643/250000),(469101/1000000)), ((3891/31250),(539839/1000000)), ((165589/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(31643/250000)⟩, ⟨1,2,true,(22463/40000)⟩, ⟨2,10,true,(794561/1000000)⟩, ⟨3,0,false,(426881/1000000)⟩, ⟨3,5,true,(573119/1000000)⟩, ⟨4,12,false,(539839/1000000)⟩, ⟨5,11,true,(31643/250000)⟩, ⟨6,1,false,(59639/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31643/250000),(426881/1000000)), ((3891/31250),(59639/200000)), ((685587/1000000),(85927/100000)), ((1333/2500),(359231/500000)), ((8331/15625),(85927/100000)), ((573119/1000000),(218357/250000)), ((60843/125000),(834671/1000000)), ((219557/1000000),(107051/200000)), ((88849/500000),(274673/500000)), ((78273/125000),(846117/1000000)), ((854239/1000000),1), ((31643/250000),(467759/1000000)), ((3891/31250),(539839/1000000)), ((424013/500000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(685587/1000000)⟩, ⟨7,11,false,(467759/1000000)⟩, ⟨8,10,true,(51157/62500)⟩, ⟨9,10,true,(854239/1000000)⟩, ⟨10,3,false,(359231/500000)⟩, ⟨11,13,true,(424013/500000)⟩, ⟨12,6,false,(834671/1000000)⟩, ⟨13,9,false,(846117/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31643/250000),(426881/1000000)), ((3891/31250),(59639/200000)), ((685587/1000000),(842877/1000000)), ((1333/2500),(359231/500000)), ((8331/15625),(85927/100000)), ((573119/1000000),(218357/250000)), ((107943/200000),(834671/1000000)), ((54893/250000),(5957/12500)), ((27189/125000),(274673/500000)), ((644189/1000000),(846117/1000000)), ((854239/1000000),1), ((31643/250000),(467759/1000000)), ((3891/31250),(539839/1000000)), ((424013/500000),1)]
def cutGroup2 : List Cut := [⟨14,9,true,(644189/1000000)⟩, ⟨15,7,true,(54893/250000)⟩, ⟨16,8,true,(90133/500000)⟩, ⟨17,6,true,(130379/250000)⟩, ⟨17,7,false,(5957/12500)⟩, ⟨18,8,true,(27189/125000)⟩, ⟨19,6,true,(107943/200000)⟩, ⟨20,2,false,(842877/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31643/250000),(426881/1000000)), ((25001/200000),(59639/200000)), ((685587/1000000),(842877/1000000)), ((267937/500000),(359231/500000)), ((1333/2500),(842877/1000000)), ((573119/1000000),(43527/50000)), ((107943/200000),(834671/1000000)), ((54893/250000),(5957/12500)), ((27189/125000),(103743/200000)), ((644189/1000000),(846117/1000000)), ((854239/1000000),1), ((31643/250000),(422673/1000000)), ((25001/200000),(539839/1000000)), ((424013/500000),1)]
def cutGroup3 : List Cut := [⟨20,11,false,(422673/1000000)⟩, ⟨21,4,false,(842877/1000000)⟩, ⟨22,5,false,(43527/50000)⟩, ⟨23,12,true,(25001/200000)⟩, ⟨24,1,true,(25001/200000)⟩, ⟨25,4,true,(1333/2500)⟩, ⟨26,3,true,(267937/500000)⟩, ⟨27,8,false,(103743/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((129549/1000000),(423993/1000000)), ((125507/1000000),(59639/200000)), ((685587/1000000),(842877/1000000)), ((267937/500000),(359231/500000)), ((1333/2500),(842877/1000000)), ((18003/31250),(43527/50000)), ((107943/200000),(834671/1000000)), ((54893/250000),(5957/12500)), ((27189/125000),(103743/200000)), ((644189/1000000),(846117/1000000)), ((854239/1000000),1), ((3241/25000),(25837/62500)), ((125507/1000000),(261177/500000)), ((424013/500000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(129549/1000000)⟩, ⟨28,1,true,(125507/1000000)⟩, ⟨29,11,false,(25837/62500)⟩, ⟨3,0,false,(423993/1000000)⟩, ⟨3,5,true,(18003/31250)⟩, ⟨4,12,false,(261177/500000)⟩, ⟨30,12,true,(125507/1000000)⟩, ⟨5,11,true,(3241/25000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((129549/1000000),(423993/1000000)), ((125507/1000000),(140901/500000)), ((343291/500000),(421029/500000)), ((267937/500000),(716893/1000000)), ((1333/2500),(842877/1000000)), ((18003/31250),(21759/25000)), ((107943/200000),(834671/1000000)), ((54893/250000),(5957/12500)), ((27189/125000),(103743/200000)), ((644189/1000000),(846117/1000000)), ((436289/500000),1), ((3241/25000),(398463/1000000)), ((125507/1000000),(261177/500000)), ((425771/500000),1)]
def cutGroup5 : List Cut := [⟨6,1,false,(140901/500000)⟩, ⟨6,2,true,(343291/500000)⟩, ⟨7,11,false,(398463/1000000)⟩, ⟨9,2,false,(421029/500000)⟩, ⟨9,10,true,(436289/500000)⟩, ⟨10,3,false,(716893/1000000)⟩, ⟨11,13,true,(425771/500000)⟩, ⟨31,5,false,(21759/25000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((129549/1000000),(423993/1000000)), ((125507/1000000),(140901/500000)), ((343291/500000),(421029/500000)), ((267937/500000),(716893/1000000)), ((1333/2500),(421029/500000)), ((18003/31250),(21759/25000)), ((54071/100000),(32693/40000)), ((111299/500000),(460793/1000000)), ((218507/1000000),(103743/200000)), ((81029/125000),(419903/500000)), ((436289/500000),1), ((3241/25000),(398463/1000000)), ((125507/1000000),(261177/500000)), ((425771/500000),1)]
def cutGroup6 : List Cut := [⟨12,6,false,(32693/40000)⟩, ⟨13,9,false,(419903/500000)⟩, ⟨14,9,true,(81029/125000)⟩, ⟨15,7,true,(111299/500000)⟩, ⟨17,7,false,(460793/1000000)⟩, ⟨18,8,true,(218507/1000000)⟩, ⟨19,6,true,(54071/100000)⟩, ⟨32,4,false,(421029/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((32447/250000),(423993/1000000)), ((125617/1000000),(140901/500000)), ((343291/500000),(210399/250000)), ((267937/500000),(716893/1000000)), ((267937/500000),(210399/250000)), ((18003/31250),(54383/62500)), ((54071/100000),(32693/40000)), ((111299/500000),(460793/1000000)), ((218507/1000000),(103743/200000)), ((81029/125000),(419903/500000)), ((436289/500000),1), ((32447/250000),(398463/1000000)), ((125617/1000000),(261177/500000)), ((425771/500000),1)]
def cutGroup7 : List Cut := [⟨33,0,true,(32447/250000)⟩, ⟨34,11,true,(32447/250000)⟩, ⟨20,2,false,(210399/250000)⟩, ⟨21,4,false,(210399/250000)⟩, ⟨22,5,false,(54383/62500)⟩, ⟨23,12,true,(125617/1000000)⟩, ⟨24,1,true,(125617/1000000)⟩, ⟨25,4,true,(267937/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((32473/250000),(423581/1000000)), ((25127/200000),(140901/500000)), ((343291/500000),(210399/250000)), ((537017/1000000),(716893/1000000)), ((267937/500000),(210399/250000)), ((576439/1000000),(54383/62500)), ((54071/100000),(32693/40000)), ((111299/500000),(460793/1000000)), ((218507/1000000),(509981/1000000)), ((81029/125000),(419903/500000)), ((436289/500000),1), ((32447/250000),(398463/1000000)), ((25127/200000),(520947/1000000)), ((425771/500000),1)]
def cutGroup8 : List Cut := [⟨26,3,true,(537017/1000000)⟩, ⟨27,8,false,(509981/1000000)⟩, ⟨0,0,true,(32473/250000)⟩, ⟨28,1,true,(25127/200000)⟩, ⟨3,0,false,(423581/1000000)⟩, ⟨3,5,true,(576439/1000000)⟩, ⟨4,12,false,(520947/1000000)⟩, ⟨30,12,true,(25127/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((32473/250000),(423581/1000000)), ((25127/200000),(280521/1000000)), ((68671/100000),(841567/1000000)), ((537017/1000000),(71671/100000)), ((267937/500000),(210399/250000)), ((576439/1000000),(54383/62500)), ((54071/100000),(32693/40000)), ((111299/500000),(460793/1000000)), ((218507/1000000),(509981/1000000)), ((81029/125000),(419903/500000)), ((873201/1000000),1), ((25979/200000),(24803/62500)), ((25127/200000),(520947/1000000)), ((852359/1000000),1)]
def cutGroup9 : List Cut := [⟨5,11,true,(25979/200000)⟩, ⟨6,1,false,(280521/1000000)⟩, ⟨6,2,true,(68671/100000)⟩, ⟨7,11,false,(24803/62500)⟩, ⟨9,2,false,(841567/1000000)⟩, ⟨9,10,true,(873201/1000000)⟩, ⟨10,3,false,(71671/100000)⟩, ⟨11,13,true,(852359/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((32473/250000),(423581/1000000)), ((25127/200000),(280521/1000000)), ((68671/100000),(841567/1000000)), ((537017/1000000),(71671/100000)), ((267937/500000),(210399/250000)), ((576439/1000000),(174021/200000)), ((270419/500000),(813669/1000000)), ((222893/1000000),(228807/500000)), ((43727/200000),(509981/1000000)), ((324667/500000),(419157/500000)), ((873201/1000000),1), ((25979/200000),(24803/62500)), ((25127/200000),(520947/1000000)), ((852359/1000000),1)]
def cutGroup10 : List Cut := [⟨31,5,false,(174021/200000)⟩, ⟨12,6,false,(813669/1000000)⟩, ⟨13,9,false,(419157/500000)⟩, ⟨14,9,true,(324667/500000)⟩, ⟨15,7,true,(222893/1000000)⟩, ⟨17,7,false,(228807/500000)⟩, ⟨18,8,true,(43727/200000)⟩, ⟨19,6,true,(270419/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨32,4,false,(841567/1000000)⟩, ⟨20,2,false,(420759/500000)⟩, ⟨21,4,false,(420759/500000)⟩, ⟨22,5,false,(870091/1000000)⟩, ⟨25,4,true,(537017/1000000)⟩, ⟨26,3,true,(537059/1000000)⟩, ⟨27,8,false,(127287/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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
    (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  exact coordinate_bounds p hbox hs hstate65


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-30103068247/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-49527294913/200000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-19126738977/250000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-214170046713/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-25371564351/125000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-7322183017/25000000000))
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
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-1798459421/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-13286439901/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-32076342847/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-111861234239/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-9191159607/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-26036131199/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-19361705977/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((14593698359/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-2223921541/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (3,9,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb21 := (Bracket.fact (3,9,6) false) :: tb20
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

def seeds : List Endpoint := [⟨169, false, (528817183371/1000000000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨389, false, (1339878729/2500000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨135, false, (420759/500000)⟩, ⟨349, false, (2861672253/4000000000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨128, false, (162127023139/200000000000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨125, false, (768639440727/1000000000000)⟩, ⟨249, false, (174873/200000)⟩, ⟨248, false, (20523619899/40000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨45, false, (651452399161/1000000000000)⟩, ⟨39, false, (199969597917/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨349, true, (307249099727/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨345, true, (79241/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (13286439901/62500000000)⟩, ⟨125, true, (181385814349/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (7322183017/25000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (131876164063/500000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (10476796713/100000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (12942143067/25000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨34, true, (40949765057/100000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨27, true, (9365903309/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨24, true, (36209285209/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (528817183371/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((528817183371/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (22203794643/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((22203794643/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (11417499471/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((11417499471/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (1339878729/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((1339878729/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (656728373331/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((656728373331/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (54511029947/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((54511029947/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (420759/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((420759/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2861672253/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2861672253/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (42057647003/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((42057647003/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (174873/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((174873/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (162127023139/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((162127023139/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (82092853511/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((82092853511/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (768639440727/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((768639440727/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (174873/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((174873/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (20523619899/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((20523619899/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (326714297231/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((326714297231/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (715883/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((715883/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (715883/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((715883/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (51308050493/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((51308050493/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (174021524619/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((174021524619/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (740199/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((740199/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (311445391041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((311445391041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (163790714791/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((163790714791/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (651452399161/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((651452399161/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (199969597917/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((199969597917/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (556463467937/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-556463467937/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (307249099727/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-307249099727/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (13582500529/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13582500529/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (79241/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-79241/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,6) false (13286439901/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-13286439901/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (181385814349/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-181385814349/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (7322183017/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-7322183017/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (28269604151/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-28269604151/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (131876164063/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-131876164063/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,7) true (10476796713/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 7 false
              [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8])] ((-10476796713/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (12942143067/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-12942143067/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (164872835089/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-164872835089/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (623302889367/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-623302889367/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (40949765057/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-40949765057/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (113422201197/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-113422201197/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (9365903309/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-9365903309/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (22383778843/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-22383778843/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (36209285209/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-36209285209/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,6,9⟩
def clause : Clause := [[(-1,[234, 369]), (1,[236, 349]), (-1,[239, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 5 0 1 6 8
def clause : Clause := [[(-1,[16, 458]), (-1,[168, 45]), (-1,[68, 145]), (1,[18, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 4 8 9
def clause : Clause := [[(-1,[248, 679]), (-1,[489, 267]), (1,[289, 467]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 9 0 2 5 7
def clause : Clause := [[(-1,[25, 679]), (1,[257, 69]), (-1,[57, 269]), (-1,[27, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [[(-1,[458, 269]), (-1,[589, 246]), (1,[489, 256]), (-1,[459, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,2,3,5,8⟩
def clause : Clause := [[(-1,[239, 589]), (-1,[259, 389]), (1,[289, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.1
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [65, 63, 25], ⟨69, true, (290767/1000000)⟩⟩, ⟨.polynomial 1, [61, 51, 40], ⟨239, true, (56219/125000)⟩⟩, ⟨.polynomial 1, [18, 52, 41], ⟨237, false, (529883/1000000)⟩⟩, ⟨.polynomial 2, [59, 53, 35], ⟨249, true, (478887/1000000)⟩⟩, ⟨.polynomial 3, [65, 44, 2, 50, 11], ⟨236, true, (94733/1000000)⟩⟩, ⟨.polynomial 4, [63, 51, 62, 52, 23], ⟨146, true, (200959/1000000)⟩⟩, ⟨.polynomial 5, [63, 50, 2, 52, 24], ⟨469, true, (142493/1000000)⟩⟩, ⟨.polynomial 6, [65, 43, 62, 44, 22], ⟨148, true, (199597/1000000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (199597/1000000)⟩, ⟨469, true, (142493/1000000)⟩, ⟨146, true, (200959/1000000)⟩, ⟨236, true, (94733/1000000)⟩, ⟨249, true, (478887/1000000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨239, true, (56219/125000)⟩, ⟨69, true, (290767/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [81, 43, 76, 56, 31], ⟨359, true, (31371/200000)⟩⟩, ⟨.polynomial 8, [78, 44, 77, 45, 32], ⟨589, true, (113733/1000000)⟩⟩, ⟨.polynomial 9, [87, 47, 81, 68, 22], ⟨14, true, (119491/500000)⟩⟩, ⟨.polynomial 10, [0, 42, 82, 45, 13], ⟨17, true, (105479/1000000)⟩⟩, ⟨.polynomial 11, [70, 43, 66, 46, 14], ⟨127, true, (94503/500000)⟩⟩, ⟨.polynomial 12, [60, 44, 56, 47, 15], ⟨137, true, (4479/20000)⟩⟩, ⟨.polynomial 13, [78, 41, 76, 43, 34], ⟨689, true, (122249/1000000)⟩⟩, ⟨.polynomial 14, [70, 5, 64, 51, 26], ⟨489, true, (117273/1000000)⟩⟩]
def state1 : List Endpoint := [⟨489, true, (117273/1000000)⟩, ⟨689, true, (122249/1000000)⟩, ⟨137, true, (4479/20000)⟩, ⟨127, true, (94503/500000)⟩, ⟨17, true, (105479/1000000)⟩, ⟨14, true, (119491/500000)⟩, ⟨589, true, (113733/1000000)⟩, ⟨359, true, (31371/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [84, 0, 78, 51, 38], ⟨589, true, (59381/500000)⟩⟩, ⟨.polynomial 16, [67, 55, 66, 56, 33], ⟨789, true, (126401/1000000)⟩⟩, ⟨.polynomial 17, [47, 97, 82, 76, 85, 75, 32], ⟨16, true, (37173/200000)⟩⟩, ⟨.polynomial 18, [56, 58, 50, 63, 53, 10, 23], ⟨457, true, (105231/1000000)⟩⟩, ⟨.polynomial 19, [1, 56, 49, 92, 84, 57, 40], ⟨456, true, (24959/250000)⟩⟩, ⟨.polynomial 20, [46, 10, 84, 15, 20, 55, 22], ⟨67, true, (153027/1000000)⟩⟩, ⟨.polynomial 21, [61, 80, 72, 69, 20, 56, 23], ⟨237, true, (2611/8000)⟩⟩, ⟨.polynomial 22, [48, 81, 73, 17, 74, 57, 24], ⟨267, true, (218921/1000000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (218921/1000000)⟩, ⟨237, true, (2611/8000)⟩, ⟨67, true, (153027/1000000)⟩, ⟨456, true, (24959/250000)⟩, ⟨457, true, (105231/1000000)⟩, ⟨16, true, (37173/200000)⟩, ⟨789, true, (126401/1000000)⟩, ⟨589, true, (59381/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [104, 3, 97, 81, 102, 70, 41], ⟨46, true, (23441/200000)⟩⟩, ⟨.polynomial 24, [80, 53, 9, 12, 74, 59, 38], ⟨178, true, (128841/1000000)⟩⟩, ⟨.polynomial 25, [81, 51, 10, 2, 22, 52, 35], ⟨467, true, (109973/1000000)⟩⟩, ⟨.polynomial 26, [75, 55, 64, 66, 74, 57, 33], ⟨479, true, (10839/100000)⟩⟩, ⟨.polynomial 27, [106, 10, 98, 77, 104, 11, 47], ⟨257, true, (56487/500000)⟩⟩, ⟨.polynomial 28, [4, 93, 62], ⟨48, true, (60641/200000)⟩⟩, ⟨.polynomial 29, [100, 18, 61], ⟨15, true, (291479/1000000)⟩⟩, ⟨.polynomial 30, [12, 95, 60], ⟨18, true, (74373/200000)⟩⟩]
def state3 : List Endpoint := [⟨18, true, (74373/200000)⟩, ⟨15, true, (291479/1000000)⟩, ⟨48, true, (60641/200000)⟩, ⟨257, true, (56487/500000)⟩, ⟨479, true, (10839/100000)⟩, ⟨467, true, (109973/1000000)⟩, ⟨178, true, (128841/1000000)⟩, ⟨46, true, (23441/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [10, 95, 57], ⟨69, true, (339027/1000000)⟩⟩, ⟨.polynomial 32, [28, 90, 79], ⟨234, true, (280733/1000000)⟩⟩, ⟨.polynomial 33, [11, 84, 73], ⟨239, true, (4099/8000)⟩⟩, ⟨.polynomial 34, [91, 85, 7], ⟨249, true, (494277/1000000)⟩⟩, ⟨.polynomial 35, [7, 23, 67], ⟨125, true, (19749/50000)⟩⟩, ⟨.polynomial 36, [8, 87, 67], ⟨259, true, (149487/500000)⟩⟩, ⟨.polynomial 37, [14, 90, 64], ⟨278, true, (404921/1000000)⟩⟩, ⟨.polynomial 38, [15, 89, 64], ⟨269, true, (404921/1000000)⟩⟩]
def state4 : List Endpoint := [⟨269, true, (404921/1000000)⟩, ⟨278, true, (404921/1000000)⟩, ⟨259, true, (149487/500000)⟩, ⟨125, true, (19749/50000)⟩, ⟨249, true, (494277/1000000)⟩, ⟨239, true, (4099/8000)⟩, ⟨234, true, (280733/1000000)⟩, ⟨69, true, (339027/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [86, 82, 13], ⟨347, true, (295973/1000000)⟩⟩, ⟨.polynomial 40, [87, 81, 34], ⟨349, true, (328493/1000000)⟩⟩, ⟨.polynomial 41, [28, 81, 70], ⟨139, true, (8199/20000)⟩⟩, ⟨.polynomial 42, [84, 83, 28], ⟨389, true, (308249/1000000)⟩⟩, ⟨.polynomial 43, [24, 78, 75], ⟨145, true, (291231/1000000)⟩⟩, ⟨.polynomial 44, [79, 17, 73], ⟨149, true, (29439/100000)⟩⟩, ⟨.polynomial 45, [20, 74, 28], ⟨189, true, (174121/500000)⟩⟩, ⟨.polynomial 46, [13], ⟨123, true, (280733/1000000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (280733/1000000)⟩, ⟨189, true, (174121/500000)⟩, ⟨149, true, (29439/100000)⟩, ⟨145, true, (291231/1000000)⟩, ⟨389, true, (308249/1000000)⟩, ⟨139, true, (8199/20000)⟩, ⟨349, true, (328493/1000000)⟩, ⟨347, true, (295973/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨123, true, (280733/1000000)⟩, ⟨189, true, (174121/500000)⟩, ⟨149, true, (29439/100000)⟩, ⟨145, true, (291231/1000000)⟩, ⟨389, true, (308249/1000000)⟩, ⟨139, true, (8199/20000)⟩, ⟨349, true, (328493/1000000)⟩, ⟨347, true, (295973/1000000)⟩, ⟨269, true, (404921/1000000)⟩, ⟨278, true, (404921/1000000)⟩, ⟨259, true, (149487/500000)⟩, ⟨125, true, (19749/50000)⟩, ⟨249, true, (494277/1000000)⟩, ⟨239, true, (4099/8000)⟩, ⟨234, true, (280733/1000000)⟩, ⟨69, true, (339027/1000000)⟩, ⟨18, true, (74373/200000)⟩, ⟨15, true, (291479/1000000)⟩, ⟨48, true, (60641/200000)⟩, ⟨257, true, (56487/500000)⟩, ⟨479, true, (10839/100000)⟩, ⟨237, true, (2611/8000)⟩, ⟨67, true, (153027/1000000)⟩, ⟨16, true, (37173/200000)⟩, ⟨589, true, (59381/500000)⟩, ⟨489, true, (117273/1000000)⟩, ⟨137, true, (4479/20000)⟩, ⟨127, true, (94503/500000)⟩, ⟨17, true, (105479/1000000)⟩, ⟨359, true, (31371/200000)⟩, ⟨148, true, (199597/1000000)⟩, ⟨146, true, (200959/1000000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨169, false, (528817183371/1000000000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨389, false, (1339878729/2500000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨135, false, (420759/500000)⟩, ⟨349, false, (2861672253/4000000000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨128, false, (162127023139/200000000000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨39, false, (199969597917/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨345, true, (79241/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (13286439901/62500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨34, true, (40949765057/100000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨24, true, (36209285209/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 29, 31, 32, 34, 35, 36, 39, 40, 42, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 76, 77, 78, 79, 81, 82, 83, 84, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 103, 105, 106, 107, 110, 111, 112, 114, 116, 118, 120, 121, 122, 123, 125, 126, 127, 128] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [17], ⟨13, true, (291479/1000000)⟩⟩, ⟨.polynomial 48, [4], ⟨134, false, (708769/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [53, 60, 30, 87, 20, 64, 32], ⟨478, true, (140299/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [53, 59, 85, 26, 86, 52], ⟨69, false, (639779/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [54, 60, 86, 27, 90, 7, 66], ⟨456, true, (147651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [55, 61, 87, 28, 85, 6], ⟨689, true, (130949/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 60, 87, 28, 92, 1, 67], ⟨457, true, (67679/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [56, 1, 22, 89, 100, 86, 20], ⟨236, true, (4307/31250)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (4307/31250)⟩, ⟨457, true, (67679/500000)⟩, ⟨689, true, (130949/1000000)⟩, ⟨456, true, (147651/1000000)⟩, ⟨69, false, (639779/1000000)⟩, ⟨478, true, (140299/1000000)⟩, ⟨134, false, (708769/1000000)⟩, ⟨13, true, (291479/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [56, 77, 85, 0, 18, 37, 69], ⟨569, true, (35477/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [57, 78, 86, 1, 36, 35, 69], ⟨167, true, (134137/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,3, true⟩, [56, 73, 83, 31, 103, 63], ⟨37, false, (289987/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [57, 74, 84, 32, 83, 15], ⟨789, true, (130201/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [55, 68, 86, 87, 24, 14, 37], ⟨469, true, (45211/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [55, 7, 21, 87, 103, 29, 96], ⟨16, true, (222143/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [56, 2, 87, 23, 104, 30, 97], ⟨17, true, (6133/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [55, 2, 79, 84, 85, 20], ⟨136, true, (30979/250000)⟩⟩]
def state7 : List Endpoint := [⟨136, true, (30979/250000)⟩, ⟨17, true, (6133/50000)⟩, ⟨16, true, (222143/1000000)⟩, ⟨469, true, (45211/250000)⟩, ⟨789, true, (130201/1000000)⟩, ⟨37, false, (289987/500000)⟩, ⟨167, true, (134137/1000000)⟩, ⟨569, true, (35477/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [54, 72, 81, 0, 23, 76, 13], ⟨467, true, (6919/50000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [55, 73, 82, 1, 23, 19, 42], ⟨469, true, (91763/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [53, 76, 78, 11, 110, 109, 108], ⟨27, true, (16057/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 77, 79, 12, 107, 106, 18], ⟨37, true, (191541/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [55, 78, 80, 13, 98, 31], ⟨127, true, (39113/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [56, 79, 81, 14, 62, 19], ⟨347, false, (505753/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [56, 77, 42, 82, 40, 38, 102], ⟨78, true, (80361/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [57, 78, 43, 83, 37, 23, 36], ⟨237, true, (82311/250000)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (82311/250000)⟩, ⟨78, true, (80361/200000)⟩, ⟨347, false, (505753/1000000)⟩, ⟨127, true, (39113/200000)⟩, ⟨37, true, (191541/500000)⟩, ⟨27, true, (16057/125000)⟩, ⟨469, true, (91763/500000)⟩, ⟨467, true, (6919/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨237, true, (82311/250000)⟩, ⟨78, true, (80361/200000)⟩, ⟨347, false, (505753/1000000)⟩, ⟨127, true, (39113/200000)⟩, ⟨37, true, (191541/500000)⟩, ⟨27, true, (16057/125000)⟩, ⟨469, true, (91763/500000)⟩, ⟨467, true, (6919/50000)⟩, ⟨17, true, (6133/50000)⟩, ⟨16, true, (222143/1000000)⟩, ⟨37, false, (289987/500000)⟩, ⟨167, true, (134137/1000000)⟩, ⟨569, true, (35477/250000)⟩, ⟨236, true, (4307/31250)⟩, ⟨689, true, (130949/1000000)⟩, ⟨456, true, (147651/1000000)⟩, ⟨134, false, (708769/1000000)⟩, ⟨13, true, (291479/1000000)⟩, ⟨149, true, (29439/100000)⟩, ⟨145, true, (291231/1000000)⟩, ⟨139, true, (8199/20000)⟩, ⟨269, true, (404921/1000000)⟩, ⟨257, true, (56487/500000)⟩, ⟨479, true, (10839/100000)⟩, ⟨589, true, (59381/500000)⟩, ⟨137, true, (4479/20000)⟩, ⟨146, true, (200959/1000000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨169, false, (528817183371/1000000000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨389, false, (1339878729/2500000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨135, false, (420759/500000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨345, true, (79241/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨34, true, (40949765057/100000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 16, 18, 19, 22, 23, 26, 27, 29, 32, 43, 44, 48, 50, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [29, 47, 23, 52, 51, 48, 14], ⟨678, true, (100947/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [29, 47, 48, 12, 20, 16, 54], ⟨457, true, (2148/15625)⟩⟩, ⟨.polynomial 49, [6, 74, 57], ⟨39, true, (284541/500000)⟩⟩, ⟨.polynomial 50, [79, 11, 53], ⟨15, true, (15433/50000)⟩⟩, ⟨.polynomial 51, [13, 77, 52], ⟨18, true, (408143/1000000)⟩⟩, ⟨.polynomial 52, [18, 73, 66], ⟨234, true, (20239/62500)⟩⟩, ⟨.polynomial 1, [6, 71, 61], ⟨239, true, (128811/250000)⟩⟩, ⟨.polynomial 53, [29, 10, 57], ⟨125, true, (401539/1000000)⟩⟩]
def state9 : List Endpoint := [⟨125, true, (401539/1000000)⟩, ⟨239, true, (128811/250000)⟩, ⟨234, true, (20239/62500)⟩, ⟨18, true, (408143/1000000)⟩, ⟨15, true, (15433/50000)⟩, ⟨39, true, (284541/500000)⟩, ⟨457, true, (2148/15625)⟩, ⟨678, true, (100947/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [69, 66, 15], ⟨347, true, (16219/50000)⟩⟩, ⟨.polynomial 55, [70, 65, 15], ⟨349, true, (184763/500000)⟩⟩, ⟨.polynomial 56, [67, 66, 24], ⟨389, true, (316949/1000000)⟩⟩, ⟨.polynomial 57, [9, 63, 61], ⟨145, true, (20217/62500)⟩⟩, ⟨.polynomial 58, [74, 70, 73, 37, 14], ⟨136, true, (28217/200000)⟩⟩, ⟨.polynomial 59, [7, 65, 82, 4, 29], ⟨247, true, (301251/1000000)⟩⟩, ⟨.polynomial 6, [83, 68, 81, 2, 52], ⟨148, true, (43717/200000)⟩⟩, ⟨.polynomial 60, [32, 3, 11, 77, 49], ⟨14, true, (155659/500000)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (155659/500000)⟩, ⟨148, true, (43717/200000)⟩, ⟨247, true, (301251/1000000)⟩, ⟨136, true, (28217/200000)⟩, ⟨145, true, (20217/62500)⟩, ⟨389, true, (316949/1000000)⟩, ⟨349, true, (184763/500000)⟩, ⟨347, true, (16219/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [0, 66, 12, 68, 46], ⟨17, true, (126249/1000000)⟩⟩, ⟨.polynomial 11, [86, 67, 9, 69, 47], ⟨127, true, (1969/10000)⟩⟩, ⟨.polynomial 14, [85, 42, 82, 72, 55], ⟨489, true, (118983/1000000)⟩⟩, ⟨.polynomial 61, [16, 72, 94, 9, 64], ⟨359, true, (95257/500000)⟩⟩, ⟨.polynomial 15, [95, 1, 91, 73, 65], ⟨589, true, (23869/200000)⟩⟩, ⟨.polynomial 16, [86, 10, 85, 76, 60], ⟨789, true, (131331/1000000)⟩⟩, ⟨.polynomial 62, [70, 19, 95, 42, 17, 78, 53], ⟨16, true, (120353/500000)⟩⟩, ⟨.polynomial 63, [22, 20, 24, 79, 96, 78, 54], ⟨67, true, (193047/1000000)⟩⟩]
def state11 : List Endpoint := [⟨67, true, (193047/1000000)⟩, ⟨16, true, (120353/500000)⟩, ⟨789, true, (131331/1000000)⟩, ⟨589, true, (23869/200000)⟩, ⟨359, true, (95257/500000)⟩, ⟨489, true, (118983/1000000)⟩, ⟨127, true, (1969/10000)⟩, ⟨17, true, (126249/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [79, 93, 89, 86, 17, 76, 53], ⟨237, true, (34009/100000)⟩⟩, ⟨.polynomial 22, [71, 94, 90, 51, 46, 77, 54], ⟨267, true, (61323/250000)⟩⟩, ⟨.polynomial 64, [72, 14, 75, 52, 38, 78, 55], ⟨567, true, (139547/1000000)⟩⟩, ⟨.polynomial 23, [110, 42, 105, 95, 109, 88, 67], ⟨46, true, (123417/1000000)⟩⟩, ⟨.polynomial 65, [46, 85, 48, 79, 18, 76, 44], ⟨689, true, (28181/200000)⟩⟩, ⟨.polynomial 26, [92, 76, 17, 84, 91, 78, 63], ⟨479, true, (22661/200000)⟩⟩, ⟨.polynomial 27, [112, 8, 106, 94, 35, 9, 72], ⟨257, true, (14853/125000)⟩⟩, ⟨.polynomial 28, [3, 104, 82], ⟨48, true, (309417/1000000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (309417/1000000)⟩, ⟨257, true, (14853/125000)⟩, ⟨479, true, (22661/200000)⟩, ⟨689, true, (28181/200000)⟩, ⟨46, true, (123417/1000000)⟩, ⟨567, true, (139547/1000000)⟩, ⟨267, true, (61323/250000)⟩, ⟨237, true, (34009/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨48, true, (309417/1000000)⟩, ⟨257, true, (14853/125000)⟩, ⟨479, true, (22661/200000)⟩, ⟨689, true, (28181/200000)⟩, ⟨46, true, (123417/1000000)⟩, ⟨567, true, (139547/1000000)⟩, ⟨267, true, (61323/250000)⟩, ⟨237, true, (34009/100000)⟩, ⟨67, true, (193047/1000000)⟩, ⟨16, true, (120353/500000)⟩, ⟨589, true, (23869/200000)⟩, ⟨359, true, (95257/500000)⟩, ⟨489, true, (118983/1000000)⟩, ⟨127, true, (1969/10000)⟩, ⟨17, true, (126249/1000000)⟩, ⟨148, true, (43717/200000)⟩, ⟨247, true, (301251/1000000)⟩, ⟨136, true, (28217/200000)⟩, ⟨145, true, (20217/62500)⟩, ⟨349, true, (184763/500000)⟩, ⟨347, true, (16219/50000)⟩, ⟨234, true, (20239/62500)⟩, ⟨457, true, (2148/15625)⟩, ⟨678, true, (100947/1000000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨167, true, (134137/1000000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨135, false, (420759/500000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨34, true, (40949765057/100000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 26, 30, 31, 37, 42, 43, 52, 57, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [75, 14, 50], ⟨15, true, (312249/1000000)⟩⟩, ⟨.polynomial 30, [10, 73, 49], ⟨18, true, (213353/500000)⟩⟩, ⟨.polynomial 31, [10, 73, 48], ⟨69, true, (379047/1000000)⟩⟩, ⟨.polynomial 66, [75, 45, 6], ⟨69, false, (636203/1000000)⟩⟩, ⟨.polynomial 33, [11, 68, 59], ⟨239, true, (52609/100000)⟩⟩, ⟨.polynomial 34, [21, 69, 7], ⟨249, true, (126889/250000)⟩⟩, ⟨.polynomial 35, [7, 19, 56], ⟨125, true, (102181/250000)⟩⟩, ⟨.polynomial 36, [8, 71, 56], ⟨259, true, (38103/125000)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (38103/125000)⟩, ⟨125, true, (102181/250000)⟩, ⟨249, true, (126889/250000)⟩, ⟨239, true, (52609/100000)⟩, ⟨69, false, (636203/1000000)⟩, ⟨69, true, (379047/1000000)⟩, ⟨18, true, (213353/500000)⟩, ⟨15, true, (312249/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [14, 73, 31], ⟨278, true, (439239/1000000)⟩⟩, ⟨.polynomial 38, [15, 73, 55], ⟨269, true, (107823/250000)⟩⟩, ⟨.polynomial 42, [67, 66, 13], ⟨389, true, (65381/200000)⟩⟩, ⟨.polynomial 44, [63, 13, 58], ⟨149, true, (59861/200000)⟩⟩, ⟨.polynomial 67, [62, 17, 38], ⟨156, true, (91671/250000)⟩⟩, ⟨.polynomial 68, [0, 44], ⟨146, true, (25373/125000)⟩⟩, ⟨.polynomial 46, [35], ⟨123, true, (20239/62500)⟩⟩, ⟨.polynomial 47, [14], ⟨13, true, (312249/1000000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (312249/1000000)⟩, ⟨123, true, (20239/62500)⟩, ⟨146, true, (25373/125000)⟩, ⟨156, true, (91671/250000)⟩, ⟨149, true, (59861/200000)⟩, ⟨389, true, (65381/200000)⟩, ⟨269, true, (107823/250000)⟩, ⟨278, true, (439239/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 48, [34], ⟨134, false, (42283/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [61, 67, 31, 92, 17, 71, 32], ⟨478, true, (72031/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [61, 66, 90, 27, 94, 36, 72], ⟨456, true, (75851/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 22, 16, 91, 101, 88, 14], ⟨236, true, (13929/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [61, 81, 87, 0, 13, 79, 38], ⟨156, true, (95289/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [62, 82, 88, 1, 13, 32, 74], ⟨569, true, (14907/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [63, 83, 89, 2, 35, 50, 74], ⟨167, true, (8473/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [62, 78, 87, 30, 17, 42], ⟨479, true, (113941/1000000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (113941/1000000)⟩, ⟨167, true, (8473/62500)⟩, ⟨569, true, (14907/100000)⟩, ⟨156, true, (95289/250000)⟩, ⟨236, true, (13929/100000)⟩, ⟨456, true, (75851/500000)⟩, ⟨478, true, (72031/500000)⟩, ⟨134, false, (42283/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [63, 79, 88, 31, 87, 13], ⟨789, true, (1061/8000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [61, 28, 15, 90, 105, 23, 98], ⟨16, true, (64401/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [62, 1, 90, 17, 106, 24, 99], ⟨17, true, (128493/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 13, 44, 88, 59, 57], ⟨169, false, (65263/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [61, 76, 85, 45, 48, 80, 10], ⟨467, true, (145691/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [62, 77, 86, 46, 48, 17, 41], ⟨469, true, (192491/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 80, 82, 52, 108, 107, 14], ⟨37, true, (395393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [62, 81, 83, 53, 99, 24], ⟨127, true, (198363/1000000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (198363/1000000)⟩, ⟨37, true, (395393/1000000)⟩, ⟨469, true, (192491/1000000)⟩, ⟨467, true, (145691/1000000)⟩, ⟨169, false, (65263/125000)⟩, ⟨17, true, (128493/1000000)⟩, ⟨16, true, (64401/250000)⟩, ⟨789, true, (1061/8000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [63, 82, 84, 54, 67, 15], ⟨347, false, (486643/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [63, 80, 9, 85, 37, 7, 30], ⟨67, true, (211381/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [64, 81, 10, 86, 55, 19, 29], ⟨237, true, (366183/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 82, 11, 87, 86, 83, 38], ⟨678, true, (12879/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 82, 83, 13, 54, 17, 89], ⟨457, true, (144509/1000000)⟩⟩, ⟨.polynomial 49, [6, 108, 92], ⟨39, true, (581393/1000000)⟩⟩, ⟨.polynomial 50, [113, 11, 88], ⟨15, true, (314493/1000000)⟩⟩, ⟨.polynomial 51, [13, 111, 87], ⟨18, true, (110901/250000)⟩⟩]
def state17 : List Endpoint := [⟨18, true, (110901/250000)⟩, ⟨15, true, (314493/1000000)⟩, ⟨39, true, (581393/1000000)⟩, ⟨457, true, (144509/1000000)⟩, ⟨678, true, (12879/125000)⟩, ⟨237, true, (366183/1000000)⟩, ⟨67, true, (211381/1000000)⟩, ⟨347, false, (486643/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨18, true, (110901/250000)⟩, ⟨15, true, (314493/1000000)⟩, ⟨39, true, (581393/1000000)⟩, ⟨457, true, (144509/1000000)⟩, ⟨678, true, (12879/125000)⟩, ⟨237, true, (366183/1000000)⟩, ⟨67, true, (211381/1000000)⟩, ⟨347, false, (486643/1000000)⟩, ⟨127, true, (198363/1000000)⟩, ⟨37, true, (395393/1000000)⟩, ⟨469, true, (192491/1000000)⟩, ⟨467, true, (145691/1000000)⟩, ⟨16, true, (64401/250000)⟩, ⟨479, true, (113941/1000000)⟩, ⟨569, true, (14907/100000)⟩, ⟨156, true, (95289/250000)⟩, ⟨236, true, (13929/100000)⟩, ⟨456, true, (75851/500000)⟩, ⟨134, false, (42283/62500)⟩, ⟨13, true, (312249/1000000)⟩, ⟨146, true, (25373/125000)⟩, ⟨269, true, (107823/250000)⟩, ⟨69, false, (636203/1000000)⟩, ⟨257, true, (14853/125000)⟩, ⟨589, true, (23869/200000)⟩, ⟨247, true, (301251/1000000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨135, false, (420759/500000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨34, true, (40949765057/100000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 19, 20, 21, 23, 24, 26, 30, 36, 41, 50, 56, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 0, [6, 71, 47], ⟨69, true, (397381/1000000)⟩⟩, ⟨.polynomial 52, [17, 68, 63], ⟨234, true, (32529/100000)⟩⟩, ⟨.polynomial 1, [7, 67, 58], ⟨239, true, (552183/1000000)⟩⟩, ⟨.polynomial 2, [28, 68, 16], ⟨249, true, (15881/31250)⟩⟩, ⟨.polynomial 53, [27, 12, 55], ⟨125, true, (410187/1000000)⟩⟩, ⟨.polynomial 54, [67, 64, 16], ⟨347, true, (331691/1000000)⟩⟩, ⟨.polynomial 55, [68, 63, 16], ⟨349, true, (378491/1000000)⟩⟩, ⟨.polynomial 69, [66, 65, 11], ⟨378, true, (36129/125000)⟩⟩]
def state18 : List Endpoint := [⟨378, true, (36129/125000)⟩, ⟨349, true, (378491/1000000)⟩, ⟨347, true, (331691/1000000)⟩, ⟨125, true, (410187/1000000)⟩, ⟨249, true, (15881/31250)⟩, ⟨239, true, (552183/1000000)⟩, ⟨234, true, (32529/100000)⟩, ⟨69, true, (397381/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [11, 61, 59], ⟨145, true, (330509/1000000)⟩⟩, ⟨.polynomial 70, [62, 22, 57], ⟨149, true, (299941/1000000)⟩⟩, ⟨.polynomial 71, [92, 2, 19, 79, 40], ⟨38, true, (120123/1000000)⟩⟩, ⟨.polynomial 58, [74, 70, 73, 40, 18], ⟨136, true, (1173/8000)⟩⟩, ⟨.polynomial 59, [10, 65, 80, 6, 30], ⟨247, true, (321919/1000000)⟩⟩, ⟨.polynomial 6, [81, 68, 79, 4, 52], ⟨148, true, (22159/100000)⟩⟩, ⟨.polynomial 60, [33, 5, 15, 77, 49], ⟨14, true, (325679/1000000)⟩⟩, ⟨.polynomial 10, [0, 66, 16, 68, 47], ⟨17, true, (130361/1000000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (130361/1000000)⟩, ⟨14, true, (325679/1000000)⟩, ⟨148, true, (22159/100000)⟩, ⟨247, true, (321919/1000000)⟩, ⟨136, true, (1173/8000)⟩, ⟨38, true, (120123/1000000)⟩, ⟨149, true, (299941/1000000)⟩, ⟨145, true, (330509/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 11, [84, 67, 11, 69, 48], ⟨127, true, (198661/1000000)⟩⟩, ⟨.polynomial 14, [83, 41, 81, 72, 55], ⟨489, true, (119181/1000000)⟩⟩, ⟨.polynomial 61, [20, 72, 92, 11, 64], ⟨359, true, (97483/500000)⟩⟩, ⟨.polynomial 15, [93, 1, 89, 73, 65], ⟨589, true, (29853/250000)⟩⟩, ⟨.polynomial 72, [16, 76, 85, 13, 60], ⟨479, true, (28797/250000)⟩⟩, ⟨.polynomial 22, [68, 89, 86, 41, 42, 74, 52], ⟨267, true, (125619/500000)⟩⟩, ⟨.polynomial 23, [104, 39, 99, 89, 103, 84, 63], ⟨46, true, (123943/1000000)⟩⟩, ⟨.polynomial 73, [105, 27, 28, 95, 49, 81, 50], ⟨268, true, (95837/1000000)⟩⟩]
def state20 : List Endpoint := [⟨268, true, (95837/1000000)⟩, ⟨46, true, (123943/1000000)⟩, ⟨267, true, (125619/500000)⟩, ⟨479, true, (28797/250000)⟩, ⟨589, true, (29853/250000)⟩, ⟨359, true, (97483/500000)⟩, ⟨489, true, (119181/1000000)⟩, ⟨127, true, (198661/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [14, 82, 52, 76, 17, 73, 42], ⟨689, true, (9351/62500)⟩⟩, ⟨.polynomial 74, [106, 72, 100, 46, 51, 39, 47], ⟨257, true, (119321/1000000)⟩⟩, ⟨.polynomial 28, [3, 98, 78], ⟨48, true, (309943/1000000)⟩⟩, ⟨.polynomial 29, [102, 11, 78], ⟨15, true, (316361/1000000)⟩⟩, ⟨.polynomial 66, [100, 71, 3], ⟨69, false, (156873/250000)⟩⟩, ⟨.polynomial 75, [96, 5, 81], ⟨248, true, (281837/1000000)⟩⟩, ⟨.polynomial 34, [17, 95, 9], ⟨249, true, (530107/1000000)⟩⟩, ⟨.polynomial 35, [5, 14, 82], ⟨125, true, (205491/500000)⟩⟩]
def state21 : List Endpoint := [⟨125, true, (205491/500000)⟩, ⟨249, true, (530107/1000000)⟩, ⟨248, true, (281837/1000000)⟩, ⟨69, false, (156873/250000)⟩, ⟨15, true, (316361/1000000)⟩, ⟨48, true, (309943/1000000)⟩, ⟨257, true, (119321/1000000)⟩, ⟨689, true, (9351/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 36, [6, 97, 82], ⟨259, true, (305321/1000000)⟩⟩, ⟨.polynomial 38, [11, 98, 80], ⟨269, true, (218619/500000)⟩⟩, ⟨.polynomial 44, [87, 13, 82], ⟨149, true, (75297/250000)⟩⟩, ⟨.polynomial 68, [50, 67], ⟨146, true, (42199/200000)⟩⟩, ⟨.polynomial 46, [34], ⟨123, true, (32529/100000)⟩⟩, ⟨.polynomial 47, [9], ⟨13, true, (316361/1000000)⟩⟩, ⟨.polynomial 48, [29], ⟨134, false, (669491/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [84, 90, 23, 114, 12, 94, 25], ⟨478, true, (144589/1000000)⟩⟩]
def state22 : List Endpoint := [⟨478, true, (144589/1000000)⟩, ⟨134, false, (669491/1000000)⟩, ⟨13, true, (316361/1000000)⟩, ⟨123, true, (32529/100000)⟩, ⟨146, true, (42199/200000)⟩, ⟨149, true, (75297/250000)⟩, ⟨269, true, (218619/500000)⟩, ⟨259, true, (305321/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨478, true, (144589/1000000)⟩, ⟨134, false, (669491/1000000)⟩, ⟨13, true, (316361/1000000)⟩, ⟨123, true, (32529/100000)⟩, ⟨146, true, (42199/200000)⟩, ⟨149, true, (75297/250000)⟩, ⟨269, true, (218619/500000)⟩, ⟨259, true, (305321/1000000)⟩, ⟨125, true, (205491/500000)⟩, ⟨249, true, (530107/1000000)⟩, ⟨248, true, (281837/1000000)⟩, ⟨69, false, (156873/250000)⟩, ⟨15, true, (316361/1000000)⟩, ⟨257, true, (119321/1000000)⟩, ⟨689, true, (9351/62500)⟩, ⟨268, true, (95837/1000000)⟩, ⟨46, true, (123943/1000000)⟩, ⟨589, true, (29853/250000)⟩, ⟨359, true, (97483/500000)⟩, ⟨489, true, (119181/1000000)⟩, ⟨127, true, (198661/1000000)⟩, ⟨14, true, (325679/1000000)⟩, ⟨247, true, (321919/1000000)⟩, ⟨136, true, (1173/8000)⟩, ⟨38, true, (120123/1000000)⟩, ⟨145, true, (330509/1000000)⟩, ⟨349, true, (378491/1000000)⟩, ⟨347, true, (331691/1000000)⟩, ⟨239, true, (552183/1000000)⟩, ⟨234, true, (32529/100000)⟩, ⟨69, true, (397381/1000000)⟩, ⟨18, true, (110901/250000)⟩, ⟨457, true, (144509/1000000)⟩, ⟨237, true, (366183/1000000)⟩, ⟨16, true, (64401/250000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨135, false, (420759/500000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨34, true, (40949765057/100000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 27, 28, 29, 31, 33, 34, 37, 38, 39, 40, 43, 45, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [53, 58, 80, 34, 84, 25, 64], ⟨456, true, (76293/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 15, 31, 81, 91, 78, 29], ⟨236, true, (142079/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [53, 73, 77, 0, 10, 71, 27], ⟨156, true, (386051/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [54, 74, 78, 1, 10, 21, 66], ⟨569, true, (149967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [55, 75, 79, 2, 24, 42, 66], ⟨167, true, (135887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [54, 70, 79, 38, 92, 29, 57], ⟨78, false, (306849/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [55, 71, 80, 39, 15, 32], ⟨479, true, (23607/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [53, 21, 13, 22, 95, 38, 88], ⟨16, true, (67081/250000)⟩⟩]
def state23 : List Endpoint := [⟨16, true, (67081/250000)⟩, ⟨479, true, (23607/200000)⟩, ⟨78, false, (306849/500000)⟩, ⟨167, true, (135887/1000000)⟩, ⟨569, true, (149967/1000000)⟩, ⟨156, true, (386051/1000000)⟩, ⟨236, true, (142079/1000000)⟩, ⟨456, true, (76293/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 12, 31, 79, 50, 48], ⟨169, false, (518929/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [52, 67, 76, 32, 36, 71, 9], ⟨467, true, (147599/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [53, 68, 77, 33, 36, 15, 29], ⟨469, true, (194473/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 71, 73, 43, 97, 96, 13], ⟨37, true, (39783/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [53, 72, 74, 44, 33, 24], ⟨17, true, (130741/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [54, 73, 75, 45, 89, 21], ⟨127, true, (198823/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [55, 74, 76, 46, 59, 15], ⟨347, false, (60309/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [55, 72, 8, 77, 31, 7, 45], ⟨67, true, (219583/1000000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (219583/1000000)⟩, ⟨347, false, (60309/125000)⟩, ⟨127, true, (198823/1000000)⟩, ⟨17, true, (130741/1000000)⟩, ⟨37, true, (39783/100000)⟩, ⟨469, true, (194473/1000000)⟩, ⟨467, true, (147599/1000000)⟩, ⟨169, false, (518929/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [56, 73, 9, 78, 45, 19, 44], ⟨237, true, (186403/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 74, 10, 79, 78, 75, 31], ⟨678, true, (13107/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 74, 75, 13, 43, 17, 81], ⟨457, true, (146243/1000000)⟩⟩, ⟨.polynomial 49, [7, 98, 84], ⟨39, true, (58383/100000)⟩⟩, ⟨.polynomial 50, [103, 7, 80], ⟨15, true, (316741/1000000)⟩⟩, ⟨.polynomial 51, [13, 101, 79], ⟨18, true, (113581/250000)⟩⟩, ⟨.polynomial 0, [6, 101, 78], ⟨69, true, (405583/1000000)⟩⟩, ⟨.polynomial 52, [21, 98, 94], ⟨234, true, (328079/1000000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (328079/1000000)⟩, ⟨69, true, (405583/1000000)⟩, ⟨18, true, (113581/250000)⟩, ⟨15, true, (316741/1000000)⟩, ⟨39, true, (58383/100000)⟩, ⟨457, true, (146243/1000000)⟩, ⟨678, true, (13107/125000)⟩, ⟨237, true, (186403/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 1, [7, 98, 89], ⟨239, true, (279403/500000)⟩⟩, ⟨.polynomial 2, [47, 99, 18], ⟨249, true, (266477/500000)⟩⟩, ⟨.polynomial 53, [39, 12, 86], ⟨125, true, (51393/125000)⟩⟩, ⟨.polynomial 54, [98, 95, 17], ⟨347, true, (333599/1000000)⟩⟩, ⟨.polynomial 55, [99, 94, 17], ⟨349, true, (380473/1000000)⟩⟩, ⟨.polynomial 69, [97, 96, 11], ⟨378, true, (36357/125000)⟩⟩, ⟨.polynomial 57, [11, 92, 90], ⟨145, true, (332243/1000000)⟩⟩, ⟨.polynomial 70, [93, 24, 88], ⟨149, true, (60807/200000)⟩⟩]
def state26 : List Endpoint := [⟨149, true, (60807/200000)⟩, ⟨145, true, (332243/1000000)⟩, ⟨378, true, (36357/125000)⟩, ⟨349, true, (380473/1000000)⟩, ⟨347, true, (333599/1000000)⟩, ⟨125, true, (51393/125000)⟩, ⟨249, true, (266477/500000)⟩, ⟨239, true, (279403/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨149, true, (60807/200000)⟩, ⟨145, true, (332243/1000000)⟩, ⟨378, true, (36357/125000)⟩, ⟨349, true, (380473/1000000)⟩, ⟨347, true, (333599/1000000)⟩, ⟨125, true, (51393/125000)⟩, ⟨249, true, (266477/500000)⟩, ⟨239, true, (279403/500000)⟩, ⟨234, true, (328079/1000000)⟩, ⟨69, true, (405583/1000000)⟩, ⟨18, true, (113581/250000)⟩, ⟨15, true, (316741/1000000)⟩, ⟨39, true, (58383/100000)⟩, ⟨457, true, (146243/1000000)⟩, ⟨678, true, (13107/125000)⟩, ⟨237, true, (186403/500000)⟩, ⟨67, true, (219583/1000000)⟩, ⟨347, false, (60309/125000)⟩, ⟨37, true, (39783/100000)⟩, ⟨16, true, (67081/250000)⟩, ⟨78, false, (306849/500000)⟩, ⟨569, true, (149967/1000000)⟩, ⟨156, true, (386051/1000000)⟩, ⟨456, true, (76293/500000)⟩, ⟨134, false, (669491/1000000)⟩, ⟨13, true, (316361/1000000)⟩, ⟨146, true, (42199/200000)⟩, ⟨269, true, (218619/500000)⟩, ⟨248, true, (281837/1000000)⟩, ⟨69, false, (156873/250000)⟩, ⟨589, true, (29853/250000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨135, false, (420759/500000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨34, true, (40949765057/100000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 24, 26, 28, 29, 31, 33, 34, 36, 38, 42, 43, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 71, [86, 2, 18, 73, 35], ⟨38, true, (120871/1000000)⟩⟩, ⟨.polynomial 58, [69, 65, 68, 35, 18], ⟨136, true, (147893/1000000)⟩⟩, ⟨.polynomial 59, [10, 60, 74, 6, 26], ⟨247, true, (327301/1000000)⟩⟩, ⟨.polynomial 6, [75, 63, 31, 4, 47], ⟨148, true, (223773/1000000)⟩⟩, ⟨.polynomial 60, [29, 5, 15, 72, 44], ⟨14, true, (329397/1000000)⟩⟩, ⟨.polynomial 10, [0, 61, 16, 63, 42], ⟨17, true, (16447/125000)⟩⟩, ⟨.polynomial 11, [78, 62, 11, 64, 43], ⟨127, true, (24857/125000)⟩⟩, ⟨.polynomial 14, [35, 37, 76, 67, 50], ⟨489, true, (1869/15625)⟩⟩]
def state27 : List Endpoint := [⟨489, true, (1869/15625)⟩, ⟨127, true, (24857/125000)⟩, ⟨17, true, (16447/125000)⟩, ⟨14, true, (329397/1000000)⟩, ⟨148, true, (223773/1000000)⟩, ⟨247, true, (327301/1000000)⟩, ⟨136, true, (147893/1000000)⟩, ⟨38, true, (120871/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 61, [20, 67, 86, 11, 59], ⟨359, true, (97959/500000)⟩⟩, ⟨.polynomial 15, [87, 1, 83, 68, 60], ⟨589, true, (2989/25000)⟩⟩, ⟨.polynomial 72, [16, 71, 80, 13, 55], ⟨479, true, (59331/500000)⟩⟩, ⟨.polynomial 22, [63, 83, 81, 37, 38, 69, 47], ⟨267, true, (254161/1000000)⟩⟩, ⟨.polynomial 23, [98, 35, 93, 83, 97, 79, 58], ⟨46, true, (62029/500000)⟩⟩, ⟨.polynomial 73, [99, 27, 28, 89, 44, 76, 45], ⟨268, true, (12149/125000)⟩⟩, ⟨.polynomial 65, [14, 77, 47, 71, 17, 68, 38], ⟨689, true, (4751/31250)⟩⟩, ⟨.polynomial 74, [100, 67, 94, 42, 46, 36, 44], ⟨257, true, (61021/500000)⟩⟩]
def state28 : List Endpoint := [⟨257, true, (61021/500000)⟩, ⟨689, true, (4751/31250)⟩, ⟨268, true, (12149/125000)⟩, ⟨46, true, (62029/500000)⟩, ⟨267, true, (254161/1000000)⟩, ⟨479, true, (59331/500000)⟩, ⟨589, true, (2989/25000)⟩, ⟨359, true, (97959/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [3, 92, 73], ⟨48, true, (155029/500000)⟩⟩, ⟨.polynomial 29, [96, 11, 73], ⟨15, true, (39697/125000)⟩⟩, ⟨.polynomial 66, [94, 66, 3], ⟨69, false, (156269/250000)⟩⟩, ⟨.polynomial 75, [90, 5, 76], ⟨248, true, (35399/125000)⟩⟩, ⟨.polynomial 34, [17, 90, 9], ⟨249, true, (538963/1000000)⟩⟩, ⟨.polynomial 35, [5, 14, 77], ⟨125, true, (206949/500000)⟩⟩, ⟨.polynomial 36, [6, 92, 77], ⟨259, true, (154021/500000)⟩⟩, ⟨.polynomial 38, [11, 93, 75], ⟨269, true, (440161/1000000)⟩⟩]
def state29 : List Endpoint := [⟨269, true, (440161/1000000)⟩, ⟨259, true, (154021/500000)⟩, ⟨125, true, (206949/500000)⟩, ⟨249, true, (538963/1000000)⟩, ⟨248, true, (35399/125000)⟩, ⟨69, false, (156269/250000)⟩, ⟨15, true, (39697/125000)⟩, ⟨48, true, (155029/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [82, 13, 77], ⟨149, true, (152331/500000)⟩⟩, ⟨.polynomial 68, [47, 62], ⟨146, true, (42741/200000)⟩⟩, ⟨.polynomial 46, [34], ⟨123, true, (328079/1000000)⟩⟩, ⟨.polynomial 47, [9], ⟨13, true, (39697/125000)⟩⟩, ⟨.polynomial 48, [29], ⟨134, false, (667757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [79, 85, 23, 108, 12, 89, 25], ⟨478, true, (36233/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [79, 84, 106, 49, 110, 31, 90], ⟨456, true, (38201/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [51, 45, 107, 47, 116, 15, 74], ⟨256, false, (126793/250000)⟩⟩]
def state30 : List Endpoint := [⟨256, false, (126793/250000)⟩, ⟨456, true, (38201/250000)⟩, ⟨478, true, (36233/250000)⟩, ⟨134, false, (667757/1000000)⟩, ⟨13, true, (39697/125000)⟩, ⟨123, true, (328079/1000000)⟩, ⟨146, true, (42741/200000)⟩, ⟨149, true, (152331/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [80, 17, 41, 108, 118, 105, 39], ⟨236, true, (71393/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [80, 100, 104, 0, 11, 98, 34], ⟨156, true, (77537/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [81, 101, 105, 1, 11, 25, 93], ⟨569, true, (18829/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [82, 102, 106, 2, 28, 69, 93], ⟨167, true, (135923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [81, 97, 106, 51, 119, 35, 84], ⟨78, false, (613601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [82, 98, 107, 52, 16, 40], ⟨479, true, (119443/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [80, 23, 14, 24, 122, 48, 115], ⟨16, true, (68723/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 13, 37, 106, 77, 75], ⟨169, false, (518167/1000000)⟩⟩]
def state31 : List Endpoint := [⟨169, false, (518167/1000000)⟩, ⟨16, true, (68723/250000)⟩, ⟨479, true, (119443/1000000)⟩, ⟨78, false, (613601/1000000)⟩, ⟨167, true, (135923/1000000)⟩, ⟨569, true, (18829/125000)⟩, ⟨156, true, (77537/200000)⟩, ⟨236, true, (71393/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨169, false, (518167/1000000)⟩, ⟨16, true, (68723/250000)⟩, ⟨479, true, (119443/1000000)⟩, ⟨78, false, (613601/1000000)⟩, ⟨167, true, (135923/1000000)⟩, ⟨569, true, (18829/125000)⟩, ⟨156, true, (77537/200000)⟩, ⟨236, true, (71393/500000)⟩, ⟨256, false, (126793/250000)⟩, ⟨456, true, (38201/250000)⟩, ⟨478, true, (36233/250000)⟩, ⟨134, false, (667757/1000000)⟩, ⟨13, true, (39697/125000)⟩, ⟨123, true, (328079/1000000)⟩, ⟨146, true, (42741/200000)⟩, ⟨149, true, (152331/500000)⟩, ⟨269, true, (440161/1000000)⟩, ⟨125, true, (206949/500000)⟩, ⟨248, true, (35399/125000)⟩, ⟨69, false, (156269/250000)⟩, ⟨15, true, (39697/125000)⟩, ⟨257, true, (61021/500000)⟩, ⟨689, true, (4751/31250)⟩, ⟨268, true, (12149/125000)⟩, ⟨46, true, (62029/500000)⟩, ⟨589, true, (2989/25000)⟩, ⟨489, true, (1869/15625)⟩, ⟨14, true, (329397/1000000)⟩, ⟨247, true, (327301/1000000)⟩, ⟨136, true, (147893/1000000)⟩, ⟨145, true, (332243/1000000)⟩, ⟨349, true, (380473/1000000)⟩, ⟨347, true, (333599/1000000)⟩, ⟨239, true, (279403/500000)⟩, ⟨234, true, (328079/1000000)⟩, ⟨69, true, (405583/1000000)⟩, ⟨457, true, (146243/1000000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨135, false, (420759/500000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨34, true, (40949765057/100000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 30, 32, 35, 37, 38, 41, 43, 44, 47, 48, 49, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [45, 60, 69, 29, 32, 64, 10], ⟨467, true, (148137/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [46, 61, 70, 30, 32, 16, 27], ⟨469, true, (19569/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [45, 64, 66, 38, 90, 89, 14], ⟨37, true, (398551/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [46, 65, 67, 39, 30, 23], ⟨17, true, (65873/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [47, 66, 68, 40, 82, 21], ⟨127, true, (199417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [48, 67, 69, 41, 52, 16], ⟨347, false, (120361/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [48, 65, 8, 70, 30, 7, 41], ⟨67, true, (44717/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [49, 66, 9, 71, 41, 20, 40], ⟨237, true, (188199/500000)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (188199/500000)⟩, ⟨67, true, (44717/200000)⟩, ⟨347, false, (120361/250000)⟩, ⟨127, true, (199417/1000000)⟩, ⟨17, true, (65873/500000)⟩, ⟨37, true, (398551/1000000)⟩, ⟨469, true, (19569/100000)⟩, ⟨467, true, (148137/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [50, 67, 10, 72, 71, 68, 30], ⟨678, true, (52681/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 67, 68, 13, 39, 18, 74], ⟨457, true, (9167/62500)⟩⟩, ⟨.polynomial 49, [7, 91, 77], ⟨39, true, (584551/1000000)⟩⟩, ⟨.polynomial 50, [96, 7, 73], ⟨15, true, (158873/500000)⟩⟩, ⟨.polynomial 51, [13, 94, 72], ⟨18, true, (115223/250000)⟩⟩, ⟨.polynomial 0, [6, 94, 71], ⟨69, true, (81917/200000)⟩⟩, ⟨.polynomial 52, [21, 91, 87], ⟨234, true, (164393/500000)⟩⟩, ⟨.polynomial 1, [7, 91, 82], ⟨239, true, (281199/500000)⟩⟩]
def state33 : List Endpoint := [⟨239, true, (281199/500000)⟩, ⟨234, true, (164393/500000)⟩, ⟨69, true, (81917/200000)⟩, ⟨18, true, (115223/250000)⟩, ⟨15, true, (158873/500000)⟩, ⟨39, true, (584551/1000000)⟩, ⟨457, true, (9167/62500)⟩, ⟨678, true, (52681/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 2, [44, 92, 18], ⟨249, true, (16867/31250)⟩⟩, ⟨.polynomial 53, [38, 12, 79], ⟨125, true, (414459/1000000)⟩⟩, ⟨.polynomial 54, [91, 88, 17], ⟨347, true, (334137/1000000)⟩⟩, ⟨.polynomial 55, [92, 87, 17], ⟨349, true, (38169/100000)⟩⟩, ⟨.polynomial 69, [90, 89, 11], ⟨378, true, (145681/500000)⟩⟩, ⟨.polynomial 57, [11, 85, 83], ⟨145, true, (5198/15625)⟩⟩, ⟨.polynomial 70, [86, 24, 81], ⟨149, true, (305443/1000000)⟩⟩, ⟨.polynomial 71, [115, 2, 20, 102, 64], ⟨38, true, (60543/500000)⟩⟩]
def state34 : List Endpoint := [⟨38, true, (60543/500000)⟩, ⟨149, true, (305443/1000000)⟩, ⟨145, true, (5198/15625)⟩, ⟨378, true, (145681/500000)⟩, ⟨349, true, (38169/100000)⟩, ⟨347, true, (334137/1000000)⟩, ⟨125, true, (414459/1000000)⟩, ⟨249, true, (16867/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [98, 94, 97, 64, 18], ⟨136, true, (9263/62500)⟩⟩, ⟨.polynomial 59, [10, 89, 103, 6, 36], ⟨247, true, (65741/200000)⟩⟩, ⟨.polynomial 6, [104, 92, 44, 4, 76], ⟨148, true, (28081/125000)⟩⟩, ⟨.polynomial 60, [39, 5, 15, 101, 73], ⟨14, true, (5167/15625)⟩⟩, ⟨.polynomial 10, [0, 90, 16, 92, 71], ⟨17, true, (132043/1000000)⟩⟩, ⟨.polynomial 11, [107, 91, 11, 93, 72], ⟨127, true, (199531/1000000)⟩⟩, ⟨.polynomial 14, [48, 55, 105, 96, 79], ⟨489, true, (14983/125000)⟩⟩, ⟨.polynomial 61, [20, 96, 115, 11, 88], ⟨359, true, (98207/500000)⟩⟩]
def state35 : List Endpoint := [⟨359, true, (98207/500000)⟩, ⟨489, true, (14983/125000)⟩, ⟨127, true, (199531/1000000)⟩, ⟨17, true, (132043/1000000)⟩, ⟨14, true, (5167/15625)⟩, ⟨148, true, (28081/125000)⟩, ⟨247, true, (65741/200000)⟩, ⟨136, true, (9263/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨359, true, (98207/500000)⟩, ⟨489, true, (14983/125000)⟩, ⟨127, true, (199531/1000000)⟩, ⟨17, true, (132043/1000000)⟩, ⟨148, true, (28081/125000)⟩, ⟨247, true, (65741/200000)⟩, ⟨136, true, (9263/62500)⟩, ⟨38, true, (60543/500000)⟩, ⟨149, true, (305443/1000000)⟩, ⟨145, true, (5198/15625)⟩, ⟨349, true, (38169/100000)⟩, ⟨347, true, (334137/1000000)⟩, ⟨249, true, (16867/31250)⟩, ⟨239, true, (281199/500000)⟩, ⟨234, true, (164393/500000)⟩, ⟨69, true, (81917/200000)⟩, ⟨18, true, (115223/250000)⟩, ⟨457, true, (9167/62500)⟩, ⟨678, true, (52681/500000)⟩, ⟨237, true, (188199/500000)⟩, ⟨67, true, (44717/200000)⟩, ⟨16, true, (68723/250000)⟩, ⟨78, false, (613601/1000000)⟩, ⟨569, true, (18829/125000)⟩, ⟨156, true, (77537/200000)⟩, ⟨256, false, (126793/250000)⟩, ⟨456, true, (38201/250000)⟩, ⟨134, false, (667757/1000000)⟩, ⟨146, true, (42741/200000)⟩, ⟨269, true, (440161/1000000)⟩, ⟨69, false, (156269/250000)⟩, ⟨268, true, (12149/125000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨135, false, (420759/500000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨34, true, (40949765057/100000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 25, 33, 35, 37, 38, 40, 41, 43, 46, 48, 51, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 15, [79, 1, 75, 60, 52], ⟨589, true, (23929/200000)⟩⟩, ⟨.polynomial 72, [13, 63, 72, 11, 47], ⟨479, true, (119703/1000000)⟩⟩, ⟨.polynomial 76, [63, 31, 1, 74, 62, 33, 27], ⟨489, true, (120473/1000000)⟩⟩, ⟨.polynomial 22, [56, 76, 74, 31, 32, 62, 40], ⟨267, true, (255341/1000000)⟩⟩, ⟨.polynomial 23, [91, 30, 86, 76, 90, 72, 51], ⟨46, true, (62043/500000)⟩⟩, ⟨.polynomial 73, [92, 23, 24, 82, 37, 69, 38], ⟨268, true, (97849/1000000)⟩⟩, ⟨.polynomial 65, [14, 70, 40, 64, 16, 61, 33], ⟨689, true, (152793/1000000)⟩⟩, ⟨.polynomial 74, [93, 60, 87, 36, 39, 30, 37], ⟨257, true, (24617/200000)⟩⟩]
def state36 : List Endpoint := [⟨257, true, (24617/200000)⟩, ⟨689, true, (152793/1000000)⟩, ⟨268, true, (97849/1000000)⟩, ⟨46, true, (62043/500000)⟩, ⟨267, true, (255341/1000000)⟩, ⟨489, true, (120473/1000000)⟩, ⟨479, true, (119703/1000000)⟩, ⟨589, true, (23929/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 28, [3, 85, 66], ⟨48, true, (155043/500000)⟩⟩, ⟨.polynomial 29, [89, 12, 66], ⟨15, true, (318043/1000000)⟩⟩, ⟨.polynomial 66, [87, 59, 3], ⟨69, false, (124863/200000)⟩⟩, ⟨.polynomial 75, [83, 5, 69], ⟨248, true, (283849/1000000)⟩⟩, ⟨.polynomial 34, [17, 83, 10], ⟨249, true, (16919/31250)⟩⟩, ⟨.polynomial 35, [5, 15, 70], ⟨125, true, (6494/15625)⟩⟩, ⟨.polynomial 36, [6, 85, 70], ⟨259, true, (61817/200000)⟩⟩, ⟨.polynomial 37, [11, 9, 33], ⟨278, true, (57319/125000)⟩⟩]
def state37 : List Endpoint := [⟨278, true, (57319/125000)⟩, ⟨259, true, (61817/200000)⟩, ⟨125, true, (6494/15625)⟩, ⟨249, true, (16919/31250)⟩, ⟨248, true, (283849/1000000)⟩, ⟨69, false, (124863/200000)⟩, ⟨15, true, (318043/1000000)⟩, ⟨48, true, (155043/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 38, [12, 87, 69], ⟨269, true, (441341/1000000)⟩⟩, ⟨.polynomial 42, [81, 80, 10], ⟨389, true, (338793/1000000)⟩⟩, ⟨.polynomial 44, [77, 16, 72], ⟨149, true, (305703/1000000)⟩⟩, ⟨.polynomial 68, [43, 57], ⟨146, true, (214609/1000000)⟩⟩, ⟨.polynomial 46, [34], ⟨123, true, (164393/500000)⟩⟩, ⟨.polynomial 47, [11], ⟨13, true, (318043/1000000)⟩⟩, ⟨.polynomial 48, [31], ⟨134, false, (10427/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [74, 80, 26, 103, 14, 84, 27], ⟨478, true, (145067/1000000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (145067/1000000)⟩, ⟨134, false, (10427/15625)⟩, ⟨13, true, (318043/1000000)⟩, ⟨123, true, (164393/500000)⟩, ⟨146, true, (214609/1000000)⟩, ⟨149, true, (305703/1000000)⟩, ⟨389, true, (338793/1000000)⟩, ⟨269, true, (441341/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [74, 79, 101, 45, 105, 33, 85], ⟨456, true, (76429/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [47, 43, 102, 45, 111, 17, 69], ⟨256, false, (25307/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [75, 19, 41, 103, 113, 100, 39], ⟨236, true, (14317/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [75, 95, 99, 0, 13, 93, 36], ⟨156, true, (38827/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [76, 96, 100, 1, 13, 28, 88], ⟨569, true, (150911/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [77, 97, 101, 2, 31, 64, 88], ⟨167, true, (27209/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [76, 92, 101, 49, 114, 37, 79], ⟨78, false, (613573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [77, 93, 102, 50, 18, 41], ⟨479, true, (119919/1000000)⟩⟩]
def state39 : List Endpoint := [⟨479, true, (119919/1000000)⟩, ⟨78, false, (613573/1000000)⟩, ⟨167, true, (27209/200000)⟩, ⟨569, true, (150911/1000000)⟩, ⟨156, true, (38827/100000)⟩, ⟨236, true, (14317/100000)⟩, ⟨256, false, (25307/50000)⟩, ⟨456, true, (76429/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [78, 94, 103, 51, 102, 14], ⟨789, true, (134169/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [76, 26, 16, 27, 118, 49, 111], ⟨16, true, (55739/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [77, 1, 105, 18, 119, 50, 112], ⟨17, true, (13213/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [12, 15, 41, 103, 74, 72], ⟨169, false, (258989/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [76, 91, 100, 42, 47, 95, 12], ⟨467, true, (18537/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [77, 92, 101, 43, 47, 18, 34], ⟨469, true, (1229/6250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [76, 95, 97, 55, 121, 120, 16], ⟨37, true, (398827/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [77, 96, 98, 56, 112, 25], ⟨127, true, (199767/1000000)⟩⟩]
def state40 : List Endpoint := [⟨127, true, (199767/1000000)⟩, ⟨37, true, (398827/1000000)⟩, ⟨469, true, (1229/6250)⟩, ⟨467, true, (18537/125000)⟩, ⟨169, false, (258989/500000)⟩, ⟨17, true, (13213/100000)⟩, ⟨16, true, (55739/200000)⟩, ⟨789, true, (134169/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨127, true, (199767/1000000)⟩, ⟨37, true, (398827/1000000)⟩, ⟨469, true, (1229/6250)⟩, ⟨467, true, (18537/125000)⟩, ⟨169, false, (258989/500000)⟩, ⟨17, true, (13213/100000)⟩, ⟨16, true, (55739/200000)⟩, ⟨479, true, (119919/1000000)⟩, ⟨78, false, (613573/1000000)⟩, ⟨167, true, (27209/200000)⟩, ⟨569, true, (150911/1000000)⟩, ⟨156, true, (38827/100000)⟩, ⟨236, true, (14317/100000)⟩, ⟨256, false, (25307/50000)⟩, ⟨456, true, (76429/500000)⟩, ⟨134, false, (10427/15625)⟩, ⟨13, true, (318043/1000000)⟩, ⟨123, true, (164393/500000)⟩, ⟨146, true, (214609/1000000)⟩, ⟨389, true, (338793/1000000)⟩, ⟨269, true, (441341/1000000)⟩, ⟨259, true, (61817/200000)⟩, ⟨248, true, (283849/1000000)⟩, ⟨69, false, (124863/200000)⟩, ⟨257, true, (24617/200000)⟩, ⟨689, true, (152793/1000000)⟩, ⟨268, true, (97849/1000000)⟩, ⟨46, true, (62043/500000)⟩, ⟨489, true, (120473/1000000)⟩, ⟨247, true, (65741/200000)⟩, ⟨145, true, (5198/15625)⟩, ⟨239, true, (281199/500000)⟩, ⟨234, true, (164393/500000)⟩, ⟨69, true, (81917/200000)⟩, ⟨457, true, (9167/62500)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨135, false, (420759/500000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨34, true, (40949765057/100000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 28, 29, 32, 33, 34, 35, 37, 45, 49, 53, 54, 55, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [41, 60, 62, 34, 45, 15], ⟨347, false, (48119/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [41, 58, 8, 63, 28, 7, 34], ⟨67, true, (225627/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [42, 59, 9, 64, 34, 19, 33], ⟨237, true, (377709/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [43, 60, 10, 65, 64, 61, 28], ⟨678, true, (52761/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 60, 61, 13, 34, 18, 67], ⟨457, true, (73389/500000)⟩⟩, ⟨.polynomial 50, [88, 10, 65], ⟨15, true, (31813/100000)⟩⟩, ⟨.polynomial 51, [12, 86, 64], ⟨18, true, (92939/200000)⟩⟩, ⟨.polynomial 0, [5, 86, 63], ⟨69, true, (411627/1000000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (411627/1000000)⟩, ⟨18, true, (92939/200000)⟩, ⟨15, true, (31813/100000)⟩, ⟨457, true, (73389/500000)⟩, ⟨678, true, (52761/500000)⟩, ⟨237, true, (377709/1000000)⟩, ⟨67, true, (225627/1000000)⟩, ⟨347, false, (48119/100000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [20, 83, 79], ⟨234, true, (32917/100000)⟩⟩, ⟨.polynomial 1, [6, 83, 74], ⟨239, true, (563709/1000000)⟩⟩, ⟨.polynomial 2, [39, 84, 17], ⟨249, true, (67703/125000)⟩⟩, ⟨.polynomial 53, [35, 11, 71], ⟨125, true, (103963/250000)⟩⟩, ⟨.polynomial 54, [83, 80, 15], ⟨347, true, (41787/125000)⟩⟩, ⟨.polynomial 55, [84, 79, 15], ⟨349, true, (4783/12500)⟩⟩, ⟨.polynomial 69, [82, 81, 10], ⟨378, true, (145761/500000)⟩⟩, ⟨.polynomial 57, [10, 77, 75], ⟨145, true, (166389/500000)⟩⟩]
def state42 : List Endpoint := [⟨145, true, (166389/500000)⟩, ⟨378, true, (145761/500000)⟩, ⟨349, true, (4783/12500)⟩, ⟨347, true, (41787/125000)⟩, ⟨125, true, (103963/250000)⟩, ⟨249, true, (67703/125000)⟩, ⟨239, true, (563709/1000000)⟩, ⟨234, true, (32917/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 70, [78, 23, 73], ⟨149, true, (305919/1000000)⟩⟩, ⟨.polynomial 71, [107, 2, 18, 94, 56], ⟨38, true, (121163/1000000)⟩⟩, ⟨.polynomial 58, [90, 86, 89, 56, 17], ⟨136, true, (148287/1000000)⟩⟩, ⟨.polynomial 59, [10, 81, 95, 6, 34], ⟨247, true, (65821/200000)⟩⟩, ⟨.polynomial 6, [96, 84, 42, 4, 68], ⟨148, true, (56257/250000)⟩⟩, ⟨.polynomial 60, [37, 5, 15, 93, 65], ⟨14, true, (8279/25000)⟩⟩, ⟨.polynomial 10, [0, 82, 16, 84, 63], ⟨17, true, (66109/500000)⟩⟩, ⟨.polynomial 11, [99, 83, 11, 85, 64], ⟨127, true, (39963/200000)⟩⟩]
def state43 : List Endpoint := [⟨127, true, (39963/200000)⟩, ⟨17, true, (66109/500000)⟩, ⟨14, true, (8279/25000)⟩, ⟨148, true, (56257/250000)⟩, ⟨247, true, (65821/200000)⟩, ⟨136, true, (148287/1000000)⟩, ⟨38, true, (121163/1000000)⟩, ⟨149, true, (305919/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 15, [106, 52, 102, 87, 79], ⟨589, true, (29963/250000)⟩⟩, ⟨.polynomial 72, [14, 90, 99, 11, 74], ⟨479, true, (12007/100000)⟩⟩, ⟨.polynomial 77, [16, 1, 47, 45, 72], ⟨359, true, (197031/1000000)⟩⟩, ⟨.polynomial 76, [91, 47, 2, 102, 90, 53, 40], ⟨489, true, (60547/500000)⟩⟩, ⟨.polynomial 22, [84, 104, 102, 46, 48, 90, 68], ⟨267, true, (255777/1000000)⟩⟩, ⟨.polynomial 23, [119, 43, 114, 104, 118, 100, 79], ⟨46, true, (124093/1000000)⟩⟩, ⟨.polynomial 73, [120, 26, 27, 110, 65, 97, 66], ⟨268, true, (19617/200000)⟩⟩, ⟨.polynomial 65, [14, 98, 68, 92, 17, 89, 46], ⟨689, true, (15309/100000)⟩⟩]
def state44 : List Endpoint := [⟨689, true, (15309/100000)⟩, ⟨268, true, (19617/200000)⟩, ⟨46, true, (124093/1000000)⟩, ⟨267, true, (255777/1000000)⟩, ⟨489, true, (60547/500000)⟩, ⟨359, true, (197031/1000000)⟩, ⟨479, true, (12007/100000)⟩, ⟨589, true, (29963/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨689, true, (15309/100000)⟩, ⟨268, true, (19617/200000)⟩, ⟨46, true, (124093/1000000)⟩, ⟨267, true, (255777/1000000)⟩, ⟨489, true, (60547/500000)⟩, ⟨359, true, (197031/1000000)⟩, ⟨479, true, (12007/100000)⟩, ⟨127, true, (39963/200000)⟩, ⟨17, true, (66109/500000)⟩, ⟨148, true, (56257/250000)⟩, ⟨247, true, (65821/200000)⟩, ⟨136, true, (148287/1000000)⟩, ⟨38, true, (121163/1000000)⟩, ⟨145, true, (166389/500000)⟩, ⟨349, true, (4783/12500)⟩, ⟨347, true, (41787/125000)⟩, ⟨239, true, (563709/1000000)⟩, ⟨234, true, (32917/100000)⟩, ⟨69, true, (411627/1000000)⟩, ⟨18, true, (92939/200000)⟩, ⟨457, true, (73389/500000)⟩, ⟨678, true, (52761/500000)⟩, ⟨237, true, (377709/1000000)⟩, ⟨67, true, (225627/1000000)⟩, ⟨16, true, (55739/200000)⟩, ⟨78, false, (613573/1000000)⟩, ⟨569, true, (150911/1000000)⟩, ⟨156, true, (38827/100000)⟩, ⟨269, true, (441341/1000000)⟩, ⟨69, false, (124863/200000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨34, true, (40949765057/100000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 38, 40, 42, 43, 52, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 74, [83, 50, 77, 28, 30, 26, 29], ⟨257, true, (123469/1000000)⟩⟩, ⟨.polynomial 28, [3, 75, 56], ⟨48, true, (310093/1000000)⟩⟩, ⟨.polynomial 29, [79, 10, 56], ⟨15, true, (159109/500000)⟩⟩, ⟨.polynomial 66, [77, 49, 3], ⟨69, false, (312009/500000)⟩⟩, ⟨.polynomial 75, [73, 5, 59], ⟨248, true, (56817/200000)⟩⟩, ⟨.polynomial 34, [15, 73, 11], ⟨249, true, (21687/40000)⟩⟩, ⟨.polynomial 35, [5, 13, 60], ⟨125, true, (104071/250000)⟩⟩, ⟨.polynomial 36, [6, 75, 60], ⟨259, true, (309469/1000000)⟩⟩]
def state45 : List Endpoint := [⟨259, true, (309469/1000000)⟩, ⟨125, true, (104071/250000)⟩, ⟨249, true, (21687/40000)⟩, ⟨248, true, (56817/200000)⟩, ⟨69, false, (312009/500000)⟩, ⟨15, true, (159109/500000)⟩, ⟨48, true, (310093/1000000)⟩, ⟨257, true, (123469/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 37, [11, 9, 29], ⟨278, true, (57423/125000)⟩⟩, ⟨.polynomial 38, [12, 77, 59], ⟨269, true, (441777/1000000)⟩⟩, ⟨.polynomial 42, [71, 70, 10], ⟨389, true, (33909/100000)⟩⟩, ⟨.polynomial 44, [67, 17, 62], ⟨149, true, (30607/100000)⟩⟩, ⟨.polynomial 68, [39, 48], ⟨146, true, (214933/1000000)⟩⟩, ⟨.polynomial 46, [30], ⟨123, true, (32917/100000)⟩⟩, ⟨.polynomial 47, [11], ⟨13, true, (159109/500000)⟩⟩, ⟨.polynomial 48, [28], ⟨134, false, (333611/500000)⟩⟩]
def state46 : List Endpoint := [⟨134, false, (333611/500000)⟩, ⟨13, true, (159109/500000)⟩, ⟨123, true, (32917/100000)⟩, ⟨146, true, (214933/1000000)⟩, ⟨149, true, (30607/100000)⟩, ⟨389, true, (33909/100000)⟩, ⟨269, true, (441777/1000000)⟩, ⟨278, true, (57423/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [64, 70, 24, 93, 14, 74, 25], ⟨478, true, (1161/8000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [64, 69, 91, 41, 95, 30, 75], ⟨456, true, (152871/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [43, 39, 92, 41, 101, 17, 59], ⟨256, false, (252903/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [65, 19, 37, 93, 103, 90, 35], ⟨236, true, (14331/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [65, 85, 89, 0, 13, 83, 33], ⟨156, true, (194229/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [66, 86, 90, 1, 13, 26, 78], ⟨569, true, (151093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [67, 87, 91, 2, 29, 55, 78], ⟨167, true, (4253/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [66, 82, 91, 45, 104, 35, 69], ⟨78, false, (613563/1000000)⟩⟩]
def state47 : List Endpoint := [⟨78, false, (613563/1000000)⟩, ⟨167, true, (4253/31250)⟩, ⟨569, true, (151093/1000000)⟩, ⟨156, true, (194229/500000)⟩, ⟨236, true, (14331/100000)⟩, ⟨256, false, (252903/500000)⟩, ⟨456, true, (152871/1000000)⟩, ⟨478, true, (1161/8000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [67, 83, 92, 46, 18, 38], ⟨479, true, (60071/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [68, 84, 93, 47, 92, 14], ⟨789, true, (2097/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [66, 26, 16, 27, 108, 45, 101], ⟨16, true, (351/1250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [67, 1, 95, 18, 109, 46, 102], ⟨17, true, (66267/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [12, 15, 39, 93, 65, 63], ⟨169, false, (51793/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [67, 81, 90, 40, 44, 85, 12], ⟨467, true, (74173/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [68, 82, 91, 41, 44, 18, 34], ⟨469, true, (98637/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [67, 85, 87, 51, 111, 110, 16], ⟨37, true, (398931/1000000)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (398931/1000000)⟩, ⟨469, true, (98637/500000)⟩, ⟨467, true, (74173/500000)⟩, ⟨169, false, (51793/100000)⟩, ⟨17, true, (66267/500000)⟩, ⟨16, true, (351/1250)⟩, ⟨789, true, (2097/15625)⟩, ⟨479, true, (60071/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [68, 86, 88, 52, 102, 25], ⟨127, true, (199903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [69, 87, 89, 53, 72, 17], ⟨347, false, (481127/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [69, 85, 9, 90, 36, 7, 52], ⟨67, true, (45341/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [70, 86, 10, 91, 52, 21, 51], ⟨237, true, (23643/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [71, 87, 11, 92, 91, 88, 36], ⟨678, true, (6599/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 87, 88, 14, 50, 19, 94], ⟨457, true, (29361/200000)⟩⟩, ⟨.polynomial 51, [11, 112, 90], ⟨18, true, (1167/2500)⟩⟩, ⟨.polynomial 0, [4, 112, 89], ⟨69, true, (82541/200000)⟩⟩]
def state49 : List Endpoint := [⟨69, true, (82541/200000)⟩, ⟨18, true, (1167/2500)⟩, ⟨457, true, (29361/200000)⟩, ⟨678, true, (6599/62500)⟩, ⟨237, true, (23643/62500)⟩, ⟨67, true, (45341/200000)⟩, ⟨347, false, (481127/1000000)⟩, ⟨127, true, (199903/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨69, true, (82541/200000)⟩, ⟨18, true, (1167/2500)⟩, ⟨457, true, (29361/200000)⟩, ⟨678, true, (6599/62500)⟩, ⟨237, true, (23643/62500)⟩, ⟨67, true, (45341/200000)⟩, ⟨347, false, (481127/1000000)⟩, ⟨127, true, (199903/1000000)⟩, ⟨37, true, (398931/1000000)⟩, ⟨469, true, (98637/500000)⟩, ⟨467, true, (74173/500000)⟩, ⟨17, true, (66267/500000)⟩, ⟨16, true, (351/1250)⟩, ⟨479, true, (60071/500000)⟩, ⟨78, false, (613563/1000000)⟩, ⟨569, true, (151093/1000000)⟩, ⟨156, true, (194229/500000)⟩, ⟨236, true, (14331/100000)⟩, ⟨256, false, (252903/500000)⟩, ⟨456, true, (152871/1000000)⟩, ⟨134, false, (333611/500000)⟩, ⟨146, true, (214933/1000000)⟩, ⟨389, true, (33909/100000)⟩, ⟨269, true, (441777/1000000)⟩, ⟨259, true, (309469/1000000)⟩, ⟨248, true, (56817/200000)⟩, ⟨69, false, (312009/500000)⟩, ⟨257, true, (123469/1000000)⟩, ⟨268, true, (19617/200000)⟩, ⟨489, true, (60547/500000)⟩, ⟨247, true, (65821/200000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨237, false, (529883/1000000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨235, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨35, true, (623302889367/1000000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 21, 22, 24, 27, 29, 30, 32, 35, 36, 39, 41, 44, 50, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 52, [17, 70, 66], ⟨234, true, (32931/100000)⟩⟩, ⟨.polynomial 1, [5, 70, 61], ⟨239, true, (8817/15625)⟩⟩, ⟨.polynomial 2, [32, 71, 15], ⟨249, true, (542247/1000000)⟩⟩, ⟨.polynomial 53, [30, 10, 58], ⟨125, true, (104093/250000)⟩⟩, ⟨.polynomial 54, [70, 67, 14], ⟨347, true, (167173/500000)⟩⟩, ⟨.polynomial 55, [71, 66, 14], ⟨349, true, (191637/500000)⟩⟩, ⟨.polynomial 69, [69, 68, 9], ⟨378, true, (4556/15625)⟩⟩, ⟨.polynomial 57, [9, 64, 62], ⟨145, true, (66561/200000)⟩⟩]
def state50 : List Endpoint := [⟨145, true, (66561/200000)⟩, ⟨378, true, (4556/15625)⟩, ⟨349, true, (191637/500000)⟩, ⟨347, true, (167173/500000)⟩, ⟨125, true, (104093/250000)⟩, ⟨249, true, (542247/1000000)⟩, ⟨239, true, (8817/15625)⟩, ⟨234, true, (32931/100000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 70, [65, 21, 60], ⟨149, true, (153071/500000)⟩⟩, ⟨.polynomial 71, [93, 2, 17, 81, 44], ⟨38, true, (15149/125000)⟩⟩, ⟨.polynomial 58, [77, 73, 76, 44, 16], ⟨136, true, (74153/500000)⟩⟩, ⟨.polynomial 59, [10, 68, 82, 6, 31], ⟨247, true, (329219/1000000)⟩⟩, ⟨.polynomial 6, [83, 71, 37, 4, 55], ⟨148, true, (5629/25000)⟩⟩, ⟨.polynomial 11, [84, 68, 9, 70, 50], ⟨127, true, (199921/1000000)⟩⟩, ⟨.polynomial 15, [91, 43, 87, 72, 64], ⟨589, true, (1876/15625)⟩⟩, ⟨.polynomial 72, [12, 75, 84, 9, 59], ⟨479, true, (120233/1000000)⟩⟩]
def state51 : List Endpoint := [⟨479, true, (120233/1000000)⟩, ⟨589, true, (1876/15625)⟩, ⟨127, true, (199921/1000000)⟩, ⟨148, true, (5629/25000)⟩, ⟨247, true, (329219/1000000)⟩, ⟨136, true, (74153/500000)⟩, ⟨38, true, (15149/125000)⟩, ⟨149, true, (153071/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 77, [14, 1, 40, 38, 57], ⟨359, true, (197501/1000000)⟩⟩, ⟨.polynomial 76, [76, 40, 2, 87, 75, 45, 35], ⟨489, true, (121337/1000000)⟩⟩, ⟨.polynomial 22, [69, 89, 87, 39, 41, 75, 54], ⟨267, true, (255937/1000000)⟩⟩, ⟨.polynomial 23, [103, 38, 99, 89, 102, 85, 64], ⟨46, true, (24819/200000)⟩⟩, ⟨.polynomial 73, [104, 23, 24, 95, 51, 82, 52], ⟨268, true, (24547/250000)⟩⟩, ⟨.polynomial 65, [12, 83, 54, 77, 15, 74, 41], ⟨689, true, (153233/1000000)⟩⟩, ⟨.polynomial 74, [105, 73, 100, 45, 53, 37, 48], ⟨257, true, (12363/100000)⟩⟩, ⟨.polynomial 28, [3, 98, 79], ⟨48, true, (62019/200000)⟩⟩]
def state52 : List Endpoint := [⟨48, true, (62019/200000)⟩, ⟨257, true, (12363/100000)⟩, ⟨689, true, (153233/1000000)⟩, ⟨268, true, (24547/250000)⟩, ⟨46, true, (24819/200000)⟩, ⟨267, true, (255937/1000000)⟩, ⟨489, true, (121337/1000000)⟩, ⟨359, true, (197501/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 66, [99, 71, 2], ⟨69, false, (4991/8000)⟩⟩, ⟨.polynomial 75, [95, 4, 81], ⟨248, true, (71047/250000)⟩⟩, ⟨.polynomial 34, [14, 95, 10], ⟨249, true, (135613/250000)⟩⟩, ⟨.polynomial 35, [4, 13, 82], ⟨125, true, (416551/1000000)⟩⟩, ⟨.polynomial 36, [5, 97, 82], ⟨259, true, (30963/100000)⟩⟩, ⟨.polynomial 37, [10, 8, 32], ⟨278, true, (459709/1000000)⟩⟩, ⟨.polynomial 38, [11, 99, 81], ⟨269, true, (441937/1000000)⟩⟩, ⟨.polynomial 42, [93, 92, 9], ⟨389, true, (339233/1000000)⟩⟩]
def state53 : List Endpoint := [⟨389, true, (339233/1000000)⟩, ⟨269, true, (441937/1000000)⟩, ⟨278, true, (459709/1000000)⟩, ⟨259, true, (30963/100000)⟩, ⟨125, true, (416551/1000000)⟩, ⟨249, true, (135613/250000)⟩, ⟨248, true, (71047/250000)⟩, ⟨69, false, (4991/8000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 44, [89, 16, 84], ⟨149, true, (306233/1000000)⟩⟩, ⟨.polynomial 68, [49, 70], ⟨146, true, (215037/1000000)⟩⟩, ⟨.polynomial 46, [33], ⟨123, true, (32931/100000)⟩⟩, ⟨.polynomial 48, [27], ⟨134, false, (133439/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [85, 91, 47, 114, 12, 95, 23], ⟨478, true, (29029/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [85, 90, 112, 49, 116, 29, 96], ⟨456, true, (76437/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [52, 41, 113, 43, 121, 15, 80], ⟨256, false, (126419/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [86, 17, 39, 114, 123, 111, 37], ⟨236, true, (35843/250000)⟩⟩]
def state54 : List Endpoint := [⟨236, true, (35843/250000)⟩, ⟨256, false, (126419/250000)⟩, ⟨456, true, (76437/500000)⟩, ⟨478, true, (29029/200000)⟩, ⟨134, false, (133439/200000)⟩, ⟨123, true, (32931/100000)⟩, ⟨146, true, (215037/1000000)⟩, ⟨149, true, (306233/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨236, true, (35843/250000)⟩, ⟨256, false, (126419/250000)⟩, ⟨456, true, (76437/500000)⟩, ⟨478, true, (29029/200000)⟩, ⟨134, false, (133439/200000)⟩, ⟨123, true, (32931/100000)⟩, ⟨146, true, (215037/1000000)⟩, ⟨149, true, (306233/1000000)⟩, ⟨389, true, (339233/1000000)⟩, ⟨269, true, (441937/1000000)⟩, ⟨278, true, (459709/1000000)⟩, ⟨259, true, (30963/100000)⟩, ⟨125, true, (416551/1000000)⟩, ⟨249, true, (135613/250000)⟩, ⟨248, true, (71047/250000)⟩, ⟨69, false, (4991/8000)⟩, ⟨48, true, (62019/200000)⟩, ⟨257, true, (12363/100000)⟩, ⟨689, true, (153233/1000000)⟩, ⟨268, true, (24547/250000)⟩, ⟨46, true, (24819/200000)⟩, ⟨489, true, (121337/1000000)⟩, ⟨359, true, (197501/1000000)⟩, ⟨127, true, (199921/1000000)⟩, ⟨247, true, (329219/1000000)⟩, ⟨136, true, (74153/500000)⟩, ⟨38, true, (15149/125000)⟩, ⟨145, true, (66561/200000)⟩, ⟨349, true, (191637/500000)⟩, ⟨347, true, (167173/500000)⟩, ⟨239, true, (8817/15625)⟩, ⟨234, true, (32931/100000)⟩, ⟨69, true, (82541/200000)⟩, ⟨18, true, (1167/2500)⟩, ⟨457, true, (29361/200000)⟩, ⟨237, true, (23643/62500)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨245, false, (326714297231/500000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨28, true, (113422201197/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 28, 29, 30, 32, 34, 35, 38, 39, 40, 41, 42, 44, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [49, 69, 73, 0, 12, 67, 27], ⟨156, true, (97131/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [50, 70, 74, 1, 12, 23, 62], ⟨569, true, (151207/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [51, 71, 75, 2, 25, 41, 62], ⟨167, true, (34029/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [51, 66, 75, 38, 86, 29, 53], ⟨78, false, (613559/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [52, 67, 76, 39, 17, 32], ⟨479, true, (6013/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [53, 68, 77, 40, 76, 13], ⟨789, true, (67113/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [51, 24, 15, 25, 90, 39, 85], ⟨16, true, (70483/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [52, 1, 79, 17, 91, 40, 86], ⟨17, true, (66379/500000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (66379/500000)⟩, ⟨16, true, (70483/250000)⟩, ⟨789, true, (67113/500000)⟩, ⟨479, true, (6013/50000)⟩, ⟨78, false, (613559/1000000)⟩, ⟨167, true, (34029/250000)⟩, ⟨569, true, (151207/1000000)⟩, ⟨156, true, (97131/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [12, 14, 33, 77, 50, 48], ⟨169, false, (517919/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [52, 65, 74, 34, 38, 69, 12], ⟨467, true, (74181/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [53, 66, 75, 35, 38, 17, 31], ⟨469, true, (19757/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [52, 69, 71, 45, 85, 23], ⟨127, true, (199957/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [53, 70, 72, 46, 56, 16], ⟨347, false, (481111/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [53, 68, 8, 73, 33, 6, 45], ⟨67, true, (2841/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [54, 69, 9, 74, 45, 19, 44], ⟨237, true, (378519/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 70, 10, 75, 74, 71, 33], ⟨678, true, (52807/500000)⟩⟩]
def state56 : List Endpoint := [⟨678, true, (52807/500000)⟩, ⟨237, true, (378519/1000000)⟩, ⟨67, true, (2841/12500)⟩, ⟨347, false, (481111/1000000)⟩, ⟨127, true, (199957/1000000)⟩, ⟨469, true, (19757/100000)⟩, ⟨467, true, (74181/500000)⟩, ⟨169, false, (517919/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 70, 71, 13, 43, 18, 77], ⟨457, true, (146811/1000000)⟩⟩, ⟨.polynomial 51, [10, 95, 73], ⟨18, true, (116983/250000)⟩⟩, ⟨.polynomial 0, [4, 95, 72], ⟨69, true, (2583/6250)⟩⟩, ⟨.polynomial 52, [19, 92, 88], ⟨234, true, (82343/250000)⟩⟩, ⟨.polynomial 1, [5, 92, 83], ⟨239, true, (564519/1000000)⟩⟩, ⟨.polynomial 2, [45, 93, 16], ⟨249, true, (542479/1000000)⟩⟩, ⟨.polynomial 53, [39, 10, 80], ⟨125, true, (416587/1000000)⟩⟩, ⟨.polynomial 54, [92, 89, 13], ⟨347, true, (167181/500000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (167181/500000)⟩, ⟨125, true, (416587/1000000)⟩, ⟨249, true, (542479/1000000)⟩, ⟨239, true, (564519/1000000)⟩, ⟨234, true, (82343/250000)⟩, ⟨69, true, (2583/6250)⟩, ⟨18, true, (116983/250000)⟩, ⟨457, true, (146811/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 55, [93, 88, 13], ⟨349, true, (38357/100000)⟩⟩, ⟨.polynomial 57, [8, 85, 83], ⟨145, true, (332811/1000000)⟩⟩, ⟨.polynomial 70, [86, 21, 81], ⟨149, true, (15313/50000)⟩⟩, ⟨.polynomial 58, [97, 93, 96, 66, 14], ⟨136, true, (148311/1000000)⟩⟩, ⟨.polynomial 59, [8, 88, 102, 4, 32], ⟨247, true, (164627/500000)⟩⟩, ⟨.polynomial 6, [103, 91, 43, 3, 76], ⟨148, true, (45043/200000)⟩⟩, ⟨.polynomial 11, [104, 88, 7, 90, 71], ⟨127, true, (39993/200000)⟩⟩, ⟨.polynomial 15, [111, 52, 107, 92, 84], ⟨589, true, (120147/1000000)⟩⟩]
def state58 : List Endpoint := [⟨589, true, (120147/1000000)⟩, ⟨127, true, (39993/200000)⟩, ⟨148, true, (45043/200000)⟩, ⟨247, true, (164627/500000)⟩, ⟨136, true, (148311/1000000)⟩, ⟨149, true, (15313/50000)⟩, ⟨145, true, (332811/1000000)⟩, ⟨349, true, (38357/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨589, true, (120147/1000000)⟩, ⟨127, true, (39993/200000)⟩, ⟨148, true, (45043/200000)⟩, ⟨247, true, (164627/500000)⟩, ⟨136, true, (148311/1000000)⟩, ⟨149, true, (15313/50000)⟩, ⟨145, true, (332811/1000000)⟩, ⟨349, true, (38357/100000)⟩, ⟨347, true, (167181/500000)⟩, ⟨249, true, (542479/1000000)⟩, ⟨239, true, (564519/1000000)⟩, ⟨234, true, (82343/250000)⟩, ⟨69, true, (2583/6250)⟩, ⟨18, true, (116983/250000)⟩, ⟨457, true, (146811/1000000)⟩, ⟨678, true, (52807/500000)⟩, ⟨237, true, (378519/1000000)⟩, ⟨67, true, (2841/12500)⟩, ⟨17, true, (66379/500000)⟩, ⟨16, true, (70483/250000)⟩, ⟨78, false, (613559/1000000)⟩, ⟨569, true, (151207/1000000)⟩, ⟨156, true, (97131/250000)⟩, ⟨256, false, (126419/250000)⟩, ⟨134, false, (133439/200000)⟩, ⟨146, true, (215037/1000000)⟩, ⟨389, true, (339233/1000000)⟩, ⟨269, true, (441937/1000000)⟩, ⟨259, true, (30963/100000)⟩, ⟨69, false, (4991/8000)⟩, ⟨48, true, (62019/200000)⟩, ⟨268, true, (24547/250000)⟩, ⟨46, true, (24819/200000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨139, false, (656728373331/1000000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨345, false, (42057647003/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨258, false, (82092853511/100000000000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨18, false, (740199/1000000)⟩, ⟨15, false, (311445391041/500000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (556463467937/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (164872835089/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 25, 28, 30, 31, 33, 36, 38, 40, 41, 43, 47, 48, 51, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 72, [9, 59, 67, 7, 44], ⟨479, true, (60151/500000)⟩⟩, ⟨.polynomial 77, [11, 1, 29, 27, 43], ⟨359, true, (1977/10000)⟩⟩, ⟨.polynomial 76, [60, 29, 2, 70, 59, 33, 25], ⟨489, true, (15179/125000)⟩⟩, ⟨.polynomial 22, [53, 72, 70, 28, 30, 59, 40], ⟨267, true, (31999/125000)⟩⟩, ⟨.polynomial 73, [84, 19, 20, 77, 37, 65, 38], ⟨268, true, (98229/1000000)⟩⟩, ⟨.polynomial 65, [10, 66, 40, 60, 12, 57, 29], ⟨689, true, (153297/1000000)⟩⟩, ⟨.polynomial 74, [85, 56, 82, 33, 39, 27, 35], ⟨257, true, (61853/500000)⟩⟩, ⟨.polynomial 66, [80, 53, 1], ⟨69, false, (623811/1000000)⟩⟩]
def state59 : List Endpoint := [⟨69, false, (623811/1000000)⟩, ⟨257, true, (61853/500000)⟩, ⟨689, true, (153297/1000000)⟩, ⟨268, true, (98229/1000000)⟩, ⟨267, true, (31999/125000)⟩, ⟨489, true, (15179/125000)⟩, ⟨359, true, (1977/10000)⟩, ⟨479, true, (60151/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 34, [11, 75, 7], ⟨249, true, (135639/250000)⟩⟩, ⟨.polynomial 35, [2, 10, 63], ⟨125, true, (416671/1000000)⟩⟩, ⟨.polynomial 36, [3, 77, 63], ⟨259, true, (154853/500000)⟩⟩, ⟨.polynomial 38, [7, 78, 61], ⟨269, true, (55249/125000)⟩⟩, ⟨.polynomial 42, [73, 72, 6], ⟨389, true, (339297/1000000)⟩⟩, ⟨.polynomial 44, [69, 12, 64], ⟨149, true, (153151/500000)⟩⟩, ⟨.polynomial 68, [36, 52], ⟨146, true, (107537/500000)⟩⟩, ⟨.polynomial 46, [26], ⟨123, true, (82343/250000)⟩⟩]
def state60 : List Endpoint := [⟨123, true, (82343/250000)⟩, ⟨146, true, (107537/500000)⟩, ⟨149, true, (153151/500000)⟩, ⟨389, true, (339297/1000000)⟩, ⟨269, true, (55249/125000)⟩, ⟨259, true, (154853/500000)⟩, ⟨125, true, (416671/1000000)⟩, ⟨249, true, (135639/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 48, [22], ⟨134, false, (667189/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 71, 35, 93, 47, 75, 19], ⟨478, true, (145153/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [65, 70, 91, 37, 95, 24, 76], ⟨456, true, (1223/8000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [39, 34, 92, 36, 98, 12, 62], ⟨256, false, (505613/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 14, 32, 93, 100, 90, 30], ⟨236, true, (143397/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [66, 86, 89, 0, 11, 84, 27], ⟨156, true, (7771/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [67, 87, 90, 1, 11, 20, 79], ⟨569, true, (151257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [68, 88, 91, 2, 24, 59, 79], ⟨167, true, (34031/250000)⟩⟩]
def state61 : List Endpoint := [⟨167, true, (34031/250000)⟩, ⟨569, true, (151257/1000000)⟩, ⟨156, true, (7771/20000)⟩, ⟨236, true, (143397/1000000)⟩, ⟨256, false, (505613/1000000)⟩, ⟨456, true, (1223/8000)⟩, ⟨478, true, (145153/1000000)⟩, ⟨134, false, (667189/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [68, 83, 91, 40, 15, 31], ⟨479, true, (15039/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [67, 19, 13, 20, 103, 38, 99], ⟨16, true, (8829/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 11, 30, 91, 65, 63], ⟨169, false, (129479/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [67, 79, 88, 31, 35, 83, 9], ⟨467, true, (148367/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [68, 80, 89, 32, 35, 14, 25], ⟨469, true, (98847/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [67, 83, 85, 43, 98, 19], ⟨127, true, (99991/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [68, 84, 86, 44, 71, 13], ⟨347, false, (120277/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [68, 82, 6, 87, 63, 5, 43], ⟨67, true, (11379/50000)⟩⟩]
def state62 : List Endpoint := [⟨67, true, (11379/50000)⟩, ⟨347, false, (120277/250000)⟩, ⟨127, true, (99991/500000)⟩, ⟨469, true, (98847/500000)⟩, ⟨467, true, (148367/1000000)⟩, ⟨169, false, (129479/250000)⟩, ⟨16, true, (8829/31250)⟩, ⟨479, true, (15039/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨67, true, (11379/50000)⟩, ⟨347, false, (120277/250000)⟩, ⟨127, true, (99991/500000)⟩, ⟨469, true, (98847/500000)⟩, ⟨467, true, (148367/1000000)⟩, ⟨169, false, (129479/250000)⟩, ⟨16, true, (8829/31250)⟩, ⟨479, true, (15039/125000)⟩, ⟨167, true, (34031/250000)⟩, ⟨569, true, (151257/1000000)⟩, ⟨156, true, (7771/20000)⟩, ⟨236, true, (143397/1000000)⟩, ⟨256, false, (505613/1000000)⟩, ⟨456, true, (1223/8000)⟩, ⟨134, false, (667189/1000000)⟩, ⟨123, true, (82343/250000)⟩, ⟨146, true, (107537/500000)⟩, ⟨389, true, (339297/1000000)⟩, ⟨269, true, (55249/125000)⟩, ⟨259, true, (154853/500000)⟩, ⟨69, false, (623811/1000000)⟩, ⟨257, true, (61853/500000)⟩, ⟨689, true, (153297/1000000)⟩, ⟨268, true, (98229/1000000)⟩, ⟨489, true, (15179/125000)⟩, ⟨247, true, (164627/500000)⟩, ⟨145, true, (332811/1000000)⟩, ⟨239, true, (564519/1000000)⟩, ⟨234, true, (82343/250000)⟩, ⟨48, true, (62019/200000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨139, true, (8199/20000)⟩, ⟨137, true, (4479/20000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨49, false, (163790714791/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13582500529/25000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 24, 25, 26, 27, 29, 35, 38, 42, 43, 62, 65, 66, 67, 68, 69, 70, 72, 74, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [34, 43, 7, 48, 28, 15, 27], ⟨237, true, (378617/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [35, 44, 8, 49, 48, 45, 23], ⟨678, true, (105627/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 44, 45, 10, 28, 15, 51], ⟨457, true, (146813/1000000)⟩⟩, ⟨.polynomial 51, [9, 67, 47], ⟨18, true, (29283/62500)⟩⟩, ⟨.polynomial 0, [4, 67, 46], ⟨69, true, (20679/50000)⟩⟩, ⟨.polynomial 52, [16, 64, 61], ⟨234, true, (329397/1000000)⟩⟩, ⟨.polynomial 1, [5, 64, 57], ⟨239, true, (564617/1000000)⟩⟩, ⟨.polynomial 2, [32, 65, 14], ⟨249, true, (271283/500000)⟩⟩]
def state63 : List Endpoint := [⟨249, true, (271283/500000)⟩, ⟨239, true, (564617/1000000)⟩, ⟨234, true, (329397/1000000)⟩, ⟨69, true, (20679/50000)⟩, ⟨18, true, (29283/62500)⟩, ⟨457, true, (146813/1000000)⟩, ⟨678, true, (105627/1000000)⟩, ⟨237, true, (378617/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 53, [29, 10, 54], ⟨125, true, (26043/62500)⟩⟩, ⟨.polynomial 54, [65, 63, 13], ⟨347, true, (334367/1000000)⟩⟩, ⟨.polynomial 55, [66, 62, 13], ⟨349, true, (191847/500000)⟩⟩, ⟨.polynomial 57, [8, 59, 57], ⟨145, true, (332813/1000000)⟩⟩, ⟨.polynomial 70, [60, 19, 55], ⟨149, true, (38289/125000)⟩⟩, ⟨.polynomial 58, [70, 67, 69, 46, 14], ⟨136, true, (18539/125000)⟩⟩, ⟨.polynomial 59, [8, 62, 74, 4, 28], ⟨247, true, (65853/200000)⟩⟩, ⟨.polynomial 11, [75, 61, 6, 63, 50], ⟨127, true, (39997/200000)⟩⟩]
def state64 : List Endpoint := [⟨127, true, (39997/200000)⟩, ⟨247, true, (65853/200000)⟩, ⟨136, true, (18539/125000)⟩, ⟨149, true, (38289/125000)⟩, ⟨145, true, (332813/1000000)⟩, ⟨349, true, (191847/500000)⟩, ⟨347, true, (334367/1000000)⟩, ⟨125, true, (26043/62500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 15, [82, 40, 78, 65, 57], ⟨589, true, (120179/1000000)⟩⟩, ⟨.polynomial 72, [9, 68, 75, 6, 55], ⟨479, true, (120329/1000000)⟩⟩, ⟨.polynomial 77, [11, 1, 37, 35, 55], ⟨359, true, (98893/500000)⟩⟩, ⟨.polynomial 76, [69, 37, 2, 78, 68, 42, 31], ⟨489, true, (12147/100000)⟩⟩, ⟨.polynomial 22, [62, 80, 78, 36, 38, 68, 54], ⟨267, true, (256011/1000000)⟩⟩, ⟨.polynomial 73, [91, 19, 20, 85, 51, 74, 52], ⟨268, true, (98247/1000000)⟩⟩, ⟨.polynomial 65, [9, 75, 54, 69, 11, 66, 36], ⟨689, true, (153323/1000000)⟩⟩, ⟨.polynomial 74, [92, 65, 90, 41, 53, 32, 43], ⟨257, true, (123737/1000000)⟩⟩]
def state65 : List Endpoint := [⟨257, true, (123737/1000000)⟩, ⟨689, true, (153323/1000000)⟩, ⟨268, true, (98247/1000000)⟩, ⟨267, true, (256011/1000000)⟩, ⟨489, true, (12147/100000)⟩, ⟨359, true, (98893/500000)⟩, ⟨479, true, (120329/1000000)⟩, ⟨589, true, (120179/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨257, true, (123737/1000000)⟩, ⟨689, true, (153323/1000000)⟩, ⟨268, true, (98247/1000000)⟩, ⟨267, true, (256011/1000000)⟩, ⟨489, true, (12147/100000)⟩, ⟨359, true, (98893/500000)⟩, ⟨479, true, (120329/1000000)⟩, ⟨127, true, (39997/200000)⟩, ⟨247, true, (65853/200000)⟩, ⟨136, true, (18539/125000)⟩, ⟨145, true, (332813/1000000)⟩, ⟨349, true, (191847/500000)⟩, ⟨239, true, (564617/1000000)⟩, ⟨234, true, (329397/1000000)⟩, ⟨69, true, (20679/50000)⟩, ⟨18, true, (29283/62500)⟩, ⟨457, true, (146813/1000000)⟩, ⟨237, true, (378617/1000000)⟩, ⟨156, true, (7771/20000)⟩, ⟨48, true, (62019/200000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨138, false, (54511029947/100000000000)⟩, ⟨289, false, (174873/200000)⟩, ⟨239, false, (715883/1000000)⟩, ⟨234, false, (51308050493/100000000000)⟩, ⟨89, false, (174021524619/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 17, 18, 19, 20, 21, 23, 34, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 66, [46, 28, 1], ⟨69, false, (124757/200000)⟩⟩, ⟨.polynomial 34, [9, 43, 7], ⟨249, true, (271297/500000)⟩⟩, ⟨.polynomial 35, [2, 9, 35], ⟨125, true, (208361/500000)⟩⟩, ⟨.polynomial 36, [3, 45, 35], ⟨259, true, (309737/1000000)⟩⟩, ⟨.polynomial 38, [7, 46, 33], ⟨269, true, (442011/1000000)⟩⟩, ⟨.polynomial 44, [40, 11, 35], ⟨149, true, (306329/1000000)⟩⟩, ⟨.polynomial 68, [24, 29], ⟨146, true, (13443/62500)⟩⟩, ⟨.polynomial 46, [20], ⟨123, true, (329397/1000000)⟩⟩]
def state66 : List Endpoint := [⟨123, true, (329397/1000000)⟩, ⟨146, true, (13443/62500)⟩, ⟨149, true, (306329/1000000)⟩, ⟨269, true, (442011/1000000)⟩, ⟨259, true, (309737/1000000)⟩, ⟨125, true, (208361/500000)⟩, ⟨249, true, (271297/500000)⟩, ⟨69, false, (124757/200000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 48, [18], ⟨134, false, (667187/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [37, 10, 23, 55, 61, 54, 21], ⟨236, true, (143407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [37, 51, 53, 0, 6, 15, 46], ⟨569, true, (75639/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [37, 48, 53, 28, 9, 22], ⟨479, true, (120333/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [37, 13, 7, 14, 62, 27, 59], ⟨16, true, (282837/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [37, 44, 52, 22, 24, 7, 17], ⟨469, true, (39549/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [37, 47, 49, 30, 58, 11], ⟨127, true, (24999/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [37, 45, 3, 50, 28, 7, 27], ⟨237, true, (378657/1000000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (378657/1000000)⟩, ⟨127, true, (24999/125000)⟩, ⟨469, true, (39549/200000)⟩, ⟨16, true, (282837/1000000)⟩, ⟨479, true, (120333/1000000)⟩, ⟨569, true, (75639/500000)⟩, ⟨236, true, (143407/1000000)⟩, ⟨134, false, (667187/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [38, 46, 4, 51, 50, 47, 17], ⟨678, true, (105633/1000000)⟩⟩, ⟨.polynomial 51, [4, 63, 48], ⟨18, true, (468837/1000000)⟩⟩, ⟨.polynomial 1, [2, 60, 55], ⟨239, true, (564657/1000000)⟩⟩, ⟨.polynomial 2, [27, 61, 7], ⟨249, true, (271299/500000)⟩⟩, ⟨.polynomial 53, [20, 5, 53], ⟨125, true, (416729/1000000)⟩⟩, ⟨.polynomial 55, [62, 59, 7], ⟨349, true, (76749/200000)⟩⟩, ⟨.polynomial 11, [66, 55, 1, 57, 45], ⟨127, true, (99997/500000)⟩⟩, ⟨.polynomial 72, [3, 60, 65, 1, 49], ⟨479, true, (6017/50000)⟩⟩]
def state68 : List Endpoint := [⟨479, true, (6017/50000)⟩, ⟨127, true, (99997/500000)⟩, ⟨349, true, (76749/200000)⟩, ⟨125, true, (416729/1000000)⟩, ⟨249, true, (271299/500000)⟩, ⟨239, true, (564657/1000000)⟩, ⟨18, true, (468837/1000000)⟩, ⟨678, true, (105633/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨479, true, (6017/50000)⟩, ⟨127, true, (99997/500000)⟩, ⟨239, true, (564657/1000000)⟩, ⟨18, true, (468837/1000000)⟩, ⟨678, true, (105633/1000000)⟩, ⟨237, true, (378657/1000000)⟩, ⟨569, true, (75639/500000)⟩, ⟨134, false, (667187/1000000)⟩, ⟨146, true, (13443/62500)⟩, ⟨269, true, (442011/1000000)⟩, ⟨69, false, (124757/200000)⟩, ⟨457, true, (146813/1000000)⟩, ⟨48, true, (62019/200000)⟩, ⟨27, true, (16057/125000)⟩, ⟨37, false, (289987/500000)⟩, ⟨149, false, (22203794643/50000000000)⟩, ⟨145, false, (11417499471/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28269604151/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22383778843/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 5, 6, 7, 8, 13, 15, 17, 19, 23, 40, 43, 44, 45, 46, 47, 53, 54, 57, 58, 59, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 22, [17, 27, 25, 8, 9, 21, 15], ⟨267, true, (128009/500000)⟩⟩, ⟨.polynomial 73, [36, 5, 6, 30, 14, 23, 15], ⟨268, true, (19651/200000)⟩⟩, ⟨.polynomial 74, [36, 19, 34, 11, 15, 8, 12], ⟨257, true, (123749/1000000)⟩⟩, ⟨.polynomial 75, [29, 1, 23], ⟨248, true, (56851/200000)⟩⟩, ⟨.polynomial 35, [1, 5, 23], ⟨125, true, (416743/1000000)⟩⟩, ⟨.polynomial 38, [4, 30, 22], ⟨269, true, (221009/500000)⟩⟩, ⟨.polynomial 44, [27, 6, 24], ⟨149, true, (15317/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [23, 26, 28, 18, 34, 2], ⟨127, true, (49999/250000)⟩⟩]
def state69 : List Endpoint := [⟨127, true, (49999/250000)⟩, ⟨149, true, (15317/50000)⟩, ⟨269, true, (221009/500000)⟩, ⟨125, true, (416743/1000000)⟩, ⟨248, true, (56851/200000)⟩, ⟨257, true, (123749/1000000)⟩, ⟨268, true, (19651/200000)⟩, ⟨267, true, (128009/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-468837/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-564657/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-56851/200000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((667187/1000000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-15317/50000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-49999/250000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-221009/500000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-62019/200000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (468837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((468837/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (564657/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((564657/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (56851/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((56851/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, false, (667187/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((667187/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (15317/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((15317/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (49999/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((49999/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (221009/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((221009/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (62019/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((62019/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((32851/250000),(389699/1000000)), ((32043/250000),(271041/1000000)), ((692553/1000000),(835547/1000000)), ((134949/250000),(139383/200000)), ((269767/500000),(835547/1000000)), ((300111/500000),(856991/1000000)), ((284957/500000),(805049/1000000)), ((56097/250000),(54311/125000)), ((114437/500000),(19963/40000)), ((331441/500000),(415629/500000)), ((176777/200000),1), ((32851/250000),(74251/200000)), ((32043/250000),(257249/500000)), ((437669/500000),1)]

def box0 : Box := [((129909/1000000),(200627/500000)), ((25127/200000),(276861/1000000)), ((172573/250000),(420759/500000)), ((537059/1000000),(71671/100000)), ((537017/1000000),(420759/500000)), ((299373/500000),(870091/1000000)), ((270419/500000),(813669/1000000)), ((222893/1000000),(228807/500000)), ((43727/200000),(127287/250000)), ((324667/500000),(419157/500000)), ((873201/1000000),1), ((129909/1000000),(97903/250000)), ((25127/200000),(260431/500000)), ((852359/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(129909/1000000)⟩, ⟨1,0,false,(200627/500000)⟩, ⟨1,5,true,(299373/500000)⟩, ⟨2,12,false,(260431/500000)⟩, ⟨3,11,true,(129909/1000000)⟩, ⟨4,1,false,(276861/1000000)⟩, ⟨4,2,true,(172573/250000)⟩, ⟨5,11,false,(97903/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((129909/1000000),(200627/500000)), ((25127/200000),(276861/1000000)), ((172573/250000),(420759/500000)), ((537059/1000000),(348947/500000)), ((537017/1000000),(420759/500000)), ((299373/500000),(863899/1000000)), ((270419/500000),(406089/500000)), ((222909/1000000),(228807/500000)), ((43727/200000),(127287/250000)), ((330169/500000),(835731/1000000)), ((219047/250000),1), ((129909/1000000),(97903/250000)), ((25127/200000),(260431/500000)), ((174591/200000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(219047/250000)⟩, ⟨7,3,false,(348947/500000)⟩, ⟨8,5,false,(863899/1000000)⟩, ⟨8,13,true,(174591/200000)⟩, ⟨9,6,false,(406089/500000)⟩, ⟨10,9,false,(835731/1000000)⟩, ⟨11,9,true,(330169/500000)⟩, ⟨12,7,true,(222909/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((129909/1000000),(200627/500000)), ((7919/62500),(276861/1000000)), ((172573/250000),(104533/125000)), ((537059/1000000),(348947/500000)), ((537059/1000000),(104533/125000)), ((299373/500000),(863899/1000000)), ((567653/1000000),(406089/500000)), ((222909/1000000),(441617/1000000)), ((112221/500000),(127287/250000)), ((330169/500000),(835731/1000000)), ((219047/250000),1), ((129909/1000000),(97903/250000)), ((7919/62500),(260431/500000)), ((174591/200000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(441617/1000000)⟩, ⟨14,8,true,(112221/500000)⟩, ⟨15,6,true,(567653/1000000)⟩, ⟨16,2,false,(104533/125000)⟩, ⟨17,4,false,(104533/125000)⟩, ⟨18,12,true,(7919/62500)⟩, ⟨19,1,true,(7919/62500)⟩, ⟨20,4,true,(537059/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((131067/1000000),(197531/500000)), ((15863/125000),(276861/1000000)), ((172573/250000),(104533/125000)), ((538501/1000000),(348947/500000)), ((537059/1000000),(104533/125000)), ((18747/31250),(863899/1000000)), ((567653/1000000),(406089/500000)), ((222909/1000000),(441617/1000000)), ((112221/500000),(50547/100000)), ((330169/500000),(835731/1000000)), ((219047/250000),1), ((129909/1000000),(387799/1000000)), ((7919/62500),(515181/1000000)), ((174591/200000),1)]
def cutGroup3 : List Cut := [⟨21,3,true,(538501/1000000)⟩, ⟨22,8,false,(50547/100000)⟩, ⟨0,0,true,(131067/1000000)⟩, ⟨23,1,true,(15863/125000)⟩, ⟨24,11,false,(387799/1000000)⟩, ⟨1,0,false,(197531/500000)⟩, ⟨1,5,true,(18747/31250)⟩, ⟨2,12,false,(515181/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((131067/1000000),(197531/500000)), ((15863/125000),(271607/1000000)), ((691561/1000000),(835919/1000000)), ((538501/1000000),(174299/250000)), ((537059/1000000),(104533/125000)), ((18747/31250),(863899/1000000)), ((567653/1000000),(406089/500000)), ((222909/1000000),(441617/1000000)), ((112221/500000),(50547/100000)), ((330169/500000),(835731/1000000)), ((882761/1000000),1), ((4097/31250),(372323/1000000)), ((15863/125000),(515181/1000000)), ((174591/200000),1)]
def cutGroup4 : List Cut := [⟨25,12,true,(15863/125000)⟩, ⟨3,11,true,(4097/31250)⟩, ⟨4,1,false,(271607/1000000)⟩, ⟨4,2,true,(691561/1000000)⟩, ⟨5,11,false,(372323/1000000)⟩, ⟨6,2,false,(835919/1000000)⟩, ⟨6,10,true,(882761/1000000)⟩, ⟨7,3,false,(174299/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((131067/1000000),(197531/500000)), ((15863/125000),(271607/1000000)), ((691561/1000000),(835919/1000000)), ((538501/1000000),(174299/250000)), ((537059/1000000),(104533/125000)), ((18747/31250),(107317/125000)), ((567653/1000000),(40323/50000)), ((28011/125000),(436131/1000000)), ((2849/12500),(50547/100000)), ((330933/500000),(416417/500000)), ((882761/1000000),1), ((4097/31250),(372323/1000000)), ((15863/125000),(515181/1000000)), ((87461/100000),1)]
def cutGroup5 : List Cut := [⟨8,5,false,(107317/125000)⟩, ⟨8,13,true,(87461/100000)⟩, ⟨9,6,false,(40323/50000)⟩, ⟨10,9,false,(416417/500000)⟩, ⟨11,9,true,(330933/500000)⟩, ⟨12,7,true,(28011/125000)⟩, ⟨13,7,false,(436131/1000000)⟩, ⟨14,8,true,(2849/12500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((131167/1000000),(197531/500000)), ((63929/500000),(271607/1000000)), ((691561/1000000),(417849/500000)), ((538501/1000000),(174299/250000)), ((537059/1000000),(417849/500000)), ((18747/31250),(107317/125000)), ((284461/500000),(40323/50000)), ((28011/125000),(436131/1000000)), ((2849/12500),(50547/100000)), ((330933/500000),(416417/500000)), ((882761/1000000),1), ((131167/1000000),(372323/1000000)), ((63929/500000),(515181/1000000)), ((87461/100000),1)]
def cutGroup6 : List Cut := [⟨15,6,true,(284461/500000)⟩, ⟨26,4,false,(835919/1000000)⟩, ⟨27,0,true,(131167/1000000)⟩, ⟨28,11,true,(131167/1000000)⟩, ⟨16,2,false,(417849/500000)⟩, ⟨17,4,false,(417849/500000)⟩, ⟨18,12,true,(63929/500000)⟩, ⟨19,1,true,(63929/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((26277/200000),(389699/1000000)), ((15987/125000),(271607/1000000)), ((691561/1000000),(417849/500000)), ((269767/500000),(174299/250000)), ((538501/1000000),(417849/500000)), ((300111/500000),(107317/125000)), ((284461/500000),(40323/50000)), ((28011/125000),(436131/1000000)), ((2849/12500),(499931/1000000)), ((330933/500000),(416417/500000)), ((882761/1000000),1), ((131167/1000000),(372323/1000000)), ((63929/500000),(257249/500000)), ((87461/100000),1)]
def cutGroup7 : List Cut := [⟨20,4,true,(538501/1000000)⟩, ⟨21,3,true,(269767/500000)⟩, ⟨22,8,false,(499931/1000000)⟩, ⟨0,0,true,(26277/200000)⟩, ⟨23,1,true,(15987/125000)⟩, ⟨1,0,false,(389699/1000000)⟩, ⟨1,5,true,(300111/500000)⟩, ⟨2,12,false,(257249/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((26277/200000),(389699/1000000)), ((15987/125000),(271041/1000000)), ((692553/1000000),(835633/1000000)), ((269767/500000),(139383/200000)), ((538501/1000000),(417849/500000)), ((300111/500000),(107317/125000)), ((284461/500000),(40323/50000)), ((28011/125000),(436131/1000000)), ((2849/12500),(499931/1000000)), ((330933/500000),(416417/500000)), ((176777/200000),1), ((2053/15625),(74251/200000)), ((15987/125000),(257249/500000)), ((87461/100000),1)]
def cutGroup8 : List Cut := [⟨25,12,true,(15987/125000)⟩, ⟨3,11,true,(2053/15625)⟩, ⟨4,1,false,(271041/1000000)⟩, ⟨4,2,true,(692553/1000000)⟩, ⟨5,11,false,(74251/200000)⟩, ⟨6,2,false,(835633/1000000)⟩, ⟨6,10,true,(176777/200000)⟩, ⟨7,3,false,(139383/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((26277/200000),(389699/1000000)), ((15987/125000),(271041/1000000)), ((692553/1000000),(835633/1000000)), ((269767/500000),(139383/200000)), ((538501/1000000),(417849/500000)), ((300111/500000),(856991/1000000)), ((284461/500000),(805049/1000000)), ((56097/250000),(54311/125000)), ((114437/500000),(499931/1000000)), ((331441/500000),(415629/500000)), ((176777/200000),1), ((2053/15625),(74251/200000)), ((15987/125000),(257249/500000)), ((437669/500000),1)]
def cutGroup9 : List Cut := [⟨8,5,false,(856991/1000000)⟩, ⟨8,13,true,(437669/500000)⟩, ⟨9,6,false,(805049/1000000)⟩, ⟨10,9,false,(415629/500000)⟩, ⟨11,9,true,(331441/500000)⟩, ⟨12,7,true,(56097/250000)⟩, ⟨13,7,false,(54311/125000)⟩, ⟨14,8,true,(114437/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((32851/250000),(389699/1000000)), ((32043/250000),(271041/1000000)), ((692553/1000000),(835547/1000000)), ((269767/500000),(139383/200000)), ((538501/1000000),(835547/1000000)), ((300111/500000),(856991/1000000)), ((284957/500000),(805049/1000000)), ((56097/250000),(54311/125000)), ((114437/500000),(499931/1000000)), ((331441/500000),(415629/500000)), ((176777/200000),1), ((32851/250000),(74251/200000)), ((32043/250000),(257249/500000)), ((437669/500000),1)]
def cutGroup10 : List Cut := [⟨15,6,true,(284957/500000)⟩, ⟨26,4,false,(835633/1000000)⟩, ⟨27,0,true,(32851/250000)⟩, ⟨28,11,true,(32851/250000)⟩, ⟨16,2,false,(835547/1000000)⟩, ⟨17,4,false,(835547/1000000)⟩, ⟨18,12,true,(32043/250000)⟩, ⟨19,1,true,(32043/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨20,4,true,(269767/500000)⟩, ⟨21,3,true,(134949/250000)⟩, ⟨22,8,false,(19963/40000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  exact coordinate_bounds p hbox hs hstate69


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (2,7,5) false, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-83969805769/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2227085401/8000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-299647937/2500000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-63432153531/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-245683708011/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-319431224051/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-3350119817/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-120104248857/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-28706292133/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((81721041991/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-77917874529/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-160792246869/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-33139866049/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-58270746529/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((43011678093/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((8972661057/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-83544870397/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((5183541171/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,7,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb19 := (Bracket.fact (2,7,5) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (3,9,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb21 := (Bracket.fact (3,9,6) false) :: tb20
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

def seeds : List Endpoint := [⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[0]), ((-32851/250000),[])]
def factor15 : Polynomial := [(1,[1]), ((-32043/250000),[])]
def factor16 : Polynomial := [(-1,[2]), ((835547/1000000),[])]
def factor17 : Polynomial := [(1,[3]), ((-134949/250000),[])]
def factor18 : Polynomial := [(1,[4]), ((-269767/500000),[])]
def factor19 : Polynomial := [(-1,[5]), ((856991/1000000),[])]
def factor20 : Polynomial := [(-1,[7]), ((54311/125000),[])]
def factor21 : Polynomial := [(-1,[6]), ((805049/1000000),[])]
def factor22 : Polynomial := [(-1,[9]), ((415629/500000),[])]
def factor23 : Polynomial := [(-1,[8]), ((19963/40000),[])]
def factor24 : Polynomial := [(-1,[0]), ((389699/1000000),[])]
def factor25 : Polynomial := [(-1,[10]), (1,[])]
def factor26 : Polynomial := [(-1,[1]), ((271041/1000000),[])]
def factor27 : Polynomial := [(-1,[13]), (1,[])]
def factor28 : Polynomial := [(1,[7]), ((-56097/250000),[])]
def factor29 : Polynomial := [(1,[2]), ((-692553/1000000),[])]
def factor30 : Polynomial := [(1,[9]), ((-331441/500000),[])]
def factor31 : Polynomial := [(1,[11]), ((-32851/250000),[])]
def factor32 : Polynomial := [(1,[8]), ((-114437/500000),[])]
def factor33 : Polynomial := [(-1,[4]), ((835547/1000000),[])]
def factor34 : Polynomial := [(1,[5]), ((-300111/500000),[])]
def factor35 : Polynomial := [(1,[6]), ((-284957/500000),[])]
def factor36 : Polynomial := [(-1,[12]), ((257249/500000),[])]
def factor37 : Polynomial := [(1,[12]), ((-32043/250000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37], [(53,[14, 15]), (24,[14, 16]), (22,[15, 17]), (1,[14, 18]), (29,[15, 19]), (22,[15, 20]), (70,[14, 21]), (90,[15, 22]), (1,[14, 23]), (70,[24, 25]), (90,[26, 27]), (16,[16, 28]), (12,[29, 30]), (88,[16, 22]), (11,[16, 31]), (73,[29, 27]), (13,[17, 21]), (73,[17, 32]), (9,[17, 25]), (6,[33, 34]), (5,[18, 30]), (72,[34, 35]), (57,[34, 23]), (72,[34, 25]), (10,[34, 36]), (27,[35, 27]), (27,[28, 37]), (24,[0]), (29,[1]), (1,[2]), (70,[3]), (22,[4]), (90,[5]), (11,[6]), (27,[7]), (100,[8]), (73,[9]), (9,[10]), (6,[11]), (72,[12]), (10,[13])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (32851/250000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (32043/250000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (835547/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (134949/250000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (269767/500000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (856991/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (54311/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (805049/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (415629/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (19963/40000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (389699/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (271041/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (56097/250000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (692553/1000000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (331441/500000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (32851/250000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (114437/500000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (835547/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (300111/500000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (284957/500000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (257249/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (32043/250000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact weighted_false p hbox hs hb


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRpmmpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmmpmp
