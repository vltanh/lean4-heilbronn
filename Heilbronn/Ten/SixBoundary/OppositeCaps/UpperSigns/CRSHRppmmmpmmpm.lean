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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmpmmp

/-! The scalar contradiction of the CR/SH route Rppmmmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmmpm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,2) false, Bracket.fact (4,7,9) false, Bracket.fact (3,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((502899325091/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-801955888621/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-7027302683043/138050000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((34384454647/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((10415889/787512500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-9158750930759/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((8018596319143/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((196821469287/2200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-10364109269943/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((41179/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1891318338477/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-968375425657/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (464017/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (464017/1000000)⟩, ⟨389, false, (164508751151461/251000000000000)⟩, ⟨138, false, (164508751151461/251000000000000)⟩, ⟨358, false, (464017/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10482555683/12600200000)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨25, false, (34125678644203/50200000000000)⟩, ⟨24, false, (34407071844203/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨249, true, (201789981/630010000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (464017/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((464017/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (464017/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((464017/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (164508751151461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((164508751151461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (164508751151461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((164508751151461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (464017/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((464017/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52010516277/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52010516277/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (464017/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((464017/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52010516277/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52010516277/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (164508751151461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((164508751151461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (244002875433/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((244002875433/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (10482555683/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((10482555683/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (1154140805683/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((1154140805683/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (88892181/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((88892181/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (34125678644203/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((34125678644203/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (34407071844203/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((34407071844203/50200000000000))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (86491248848539/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-86491248848539/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (201789981/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-201789981/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10990483723/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10990483723/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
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
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(1,[257, 89]), (-1,[579, 28]), (-1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (1,[578, 29]), (-1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (-1,[178, 249]), (1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 8 0 2 7 9
def clause : Clause := [[(1,[27, 689]), (-1,[279, 68]), (-1,[79, 268]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (1,[789, 25]), (-1,[289, 57]), (-1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 9 2 1 7 8
def clause : Clause := [[(1,[127, 89]), (-1,[178, 29]), (-1,[278, 19]), (-1,[128, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(-1,[128, 369]), (-1,[189, 236]), (1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(1,[257, 189]), (-1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 7 8 3 4 6 9
def clause : Clause := [[(-1,[346, 789]), (1,[469, 378]), (-1,[369, 478]), (-1,[349, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(1,[17]), (1,[78]), (-1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.supportPent (2,3,6,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (-1,[126, 369]), (1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (-1,[68, 478]), (1,[78, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨9,0,2,6,7⟩
def clause : Clause := [[(1,[29, 679]), (-1,[69, 279]), (-1,[79, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (-1,[367, 15]), (1,[137, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [[(-1,[126, 79]), (-1,[167, 29]), (-1,[267, 19]), (1,[127, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (-1,[78, 579]), (1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,2,5,6,9⟩
def clause : Clause := [[(1,[257, 679]), (-1,[267, 579]), (-1,[279, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨9,2,5,6,7⟩
def clause : Clause := [[(1,[259, 679]), (-1,[269, 579]), (-1,[279, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 0 5 2 3 4 9
def clause : Clause := [[(-1,[234, 59]), (-1,[349, 25]), (1,[249, 35]), (-1,[239, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [[(-1,[267, 59]), (1,[679, 25]), (-1,[279, 56]), (-1,[269, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 2 9 0 5 6 7
def clause : Clause := [[(-1,[56, 279]), (1,[567, 29]), (-1,[67, 259]), (-1,[57, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 5 7 0 1 6 9
def clause : Clause := [[(-1,[16, 579]), (-1,[169, 57]), (1,[69, 157]), (-1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 5 7 2 4 1 6
def clause : Clause := [[(1,[124, 567]), (-1,[146, 257]), (-1,[126, 457]), (-1,[246, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 1 6 0 2 7 9
def clause : Clause := [[(1,[27, 169]), (-1,[279, 16]), (-1,[79, 126]), (-1,[29, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 6 8 0 5 7 9
def clause : Clause := [[(-1,[57, 689]), (-1,[579, 68]), (1,[79, 568]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 6 9 0 4 5 8
def clause : Clause := [[(-1,[45, 689]), (-1,[458, 69]), (1,[58, 469]), (-1,[48, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.supportPent (2,6,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C140

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by simpa [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,6,7,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,4,5,9) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [26, 76, 62], ⟨27, false, (33861/100000)⟩⟩, ⟨.polynomial 1, [6, 52, 37], ⟨136, false, (234707/500000)⟩⟩, ⟨.polynomial 2, [99, 77, 94, 92, 24], ⟨28, true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [94, 80, 93, 87, 21], ⟨37, true, (90239/500000)⟩⟩, ⟨.polynomial 4, [88, 79, 86, 81, 22], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [102, 75, 99, 79, 34], ⟨123, true, (55291/500000)⟩⟩, ⟨.polynomial 6, [103, 73, 98, 80, 35], ⟨239, true, (15703/100000)⟩⟩, ⟨.polynomial 7, [104, 67, 98, 81, 32], ⟨235, true, (38711/200000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (38711/200000)⟩, ⟨239, true, (15703/100000)⟩, ⟨123, true, (55291/500000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (90239/500000)⟩, ⟨28, true, (107811/1000000)⟩, ⟨136, false, (234707/500000)⟩, ⟨27, false, (33861/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 58, 66, 61, 16], ⟨136, true, (10961/100000)⟩⟩, ⟨.polynomial 9, [92, 54, 91, 55, 30], ⟨589, true, (111671/1000000)⟩⟩, ⟨.polynomial 10, [70, 49, 65, 55, 13], ⟨359, true, (132177/1000000)⟩⟩, ⟨.polynomial 11, [81, 45, 76, 54, 13], ⟨127, true, (6291/62500)⟩⟩, ⟨.polynomial 12, [71, 51, 65, 60, 19], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 13, [72, 47, 67, 56, 15], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 14, [72, 49, 64, 58, 12], ⟨469, true, (2211/20000)⟩⟩, ⟨.polynomial 15, [101, 5, 90, 61, 33], ⟨489, true, (54591/500000)⟩⟩]
def state1 : List Endpoint := [⟨489, true, (54591/500000)⟩, ⟨469, true, (2211/20000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (6291/62500)⟩, ⟨359, true, (132177/1000000)⟩, ⟨589, true, (111671/1000000)⟩, ⟨136, true, (10961/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [101, 78, 11, 83, 42], ⟨479, true, (112491/1000000)⟩⟩, ⟨.polynomial 17, [12, 78, 92, 79, 43], ⟨789, true, (177933/1000000)⟩⟩, ⟨.polynomial 18, [97, 8, 93, 57, 18], ⟨59, true, (10859/100000)⟩⟩, ⟨.polynomial 19, [86, 58, 83, 64, 20], ⟨259, true, (120113/1000000)⟩⟩, ⟨.polynomial 20, [93, 1, 82, 111, 13, 104, 48], ⟨379, true, (3427/31250)⟩⟩, ⟨.polynomial 21, [90, 96, 6, 18, 88, 99, 40], ⟨269, true, (141101/1000000)⟩⟩, ⟨.polynomial 22, [60, 19, 84, 105, 2, 99, 38], ⟨257, true, (123309/1000000)⟩⟩, ⟨.polynomial 23, [97, 102, 82, 115, 17, 108, 38], ⟨39, true, (17857/62500)⟩⟩]
def state2 : List Endpoint := [⟨39, true, (17857/62500)⟩, ⟨257, true, (123309/1000000)⟩, ⟨269, true, (141101/1000000)⟩, ⟨379, true, (3427/31250)⟩, ⟨259, true, (120113/1000000)⟩, ⟨59, true, (10859/100000)⟩, ⟨789, true, (177933/1000000)⟩, ⟨479, true, (112491/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [60, 120, 102, 94, 104, 93, 38], ⟨16, true, (69711/500000)⟩⟩, ⟨.polynomial 25, [114, 88, 71, 118, 108, 94, 44], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 26, [115, 88, 110, 93, 113, 6, 52], ⟨457, true, (127533/1000000)⟩⟩, ⟨.polynomial 27, [111, 88, 104, 7, 110, 89, 53], ⟨578, true, (236367/1000000)⟩⟩, ⟨.polynomial 28, [72, 90, 65, 95, 71, 6, 40], ⟨467, true, (61197/500000)⟩⟩, ⟨.polynomial 29, [72, 90, 63, 96, 71, 91, 41], ⟨478, true, (14519/100000)⟩⟩, ⟨.polynomial 30, [61, 6, 107, 80, 108, 9, 34], ⟨67, true, (9569/100000)⟩⟩, ⟨.polynomial 31, [126, 72, 114, 100, 28, 78, 44], ⟨46, true, (24351/200000)⟩⟩]
def state3 : List Endpoint := [⟨46, true, (24351/200000)⟩, ⟨67, true, (9569/100000)⟩, ⟨478, true, (14519/100000)⟩, ⟨467, true, (61197/500000)⟩, ⟨578, true, (236367/1000000)⟩, ⟨457, true, (127533/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨16, true, (69711/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [94, 112, 27, 97, 124, 66, 32], ⟨27, true, (116953/1000000)⟩⟩, ⟨.polynomial 33, [91, 65, 83, 75, 89, 69, 38], ⟨469, true, (59383/500000)⟩⟩, ⟨.polynomial 34, [108, 71, 104, 86, 28, 5, 43], ⟨267, true, (20383/200000)⟩⟩, ⟨.polynomial 35, [130, 66, 12, 113, 119, 98, 34], ⟨568, true, (136037/1000000)⟩⟩, ⟨.polynomial 36, [98, 114, 31, 99, 128, 67, 35], ⟨689, true, (5221/40000)⟩⟩, ⟨.polynomial 37, [111, 72, 107, 87, 31, 3, 46], ⟨269, true, (160663/1000000)⟩⟩, ⟨.polynomial 38, [112, 71, 97, 100, 32, 21, 53], ⟨379, true, (14679/125000)⟩⟩, ⟨.polynomial 39, [6, 123, 16], ⟨25, true, (166631/500000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (166631/500000)⟩, ⟨379, true, (14679/125000)⟩, ⟨269, true, (160663/1000000)⟩, ⟨689, true, (5221/40000)⟩, ⟨568, true, (136037/1000000)⟩, ⟨267, true, (20383/200000)⟩, ⟨469, true, (59383/500000)⟩, ⟨27, true, (116953/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨25, true, (166631/500000)⟩, ⟨379, true, (14679/125000)⟩, ⟨269, true, (160663/1000000)⟩, ⟨689, true, (5221/40000)⟩, ⟨568, true, (136037/1000000)⟩, ⟨267, true, (20383/200000)⟩, ⟨469, true, (59383/500000)⟩, ⟨27, true, (116953/1000000)⟩, ⟨46, true, (24351/200000)⟩, ⟨67, true, (9569/100000)⟩, ⟨478, true, (14519/100000)⟩, ⟨467, true, (61197/500000)⟩, ⟨578, true, (236367/1000000)⟩, ⟨457, true, (127533/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨16, true, (69711/500000)⟩, ⟨257, true, (123309/1000000)⟩, ⟨59, true, (10859/100000)⟩, ⟨789, true, (177933/1000000)⟩, ⟨479, true, (112491/1000000)⟩, ⟨489, true, (54591/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (6291/62500)⟩, ⟨359, true, (132177/1000000)⟩, ⟨589, true, (111671/1000000)⟩, ⟨136, true, (10961/100000)⟩, ⟨235, true, (38711/200000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (90239/500000)⟩, ⟨28, true, (107811/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (164508751151461/251000000000000)⟩, ⟨138, false, (164508751151461/251000000000000)⟩, ⟨358, false, (464017/1000000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10482555683/12600200000)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨25, false, (34125678644203/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨249, true, (201789981/630010000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 40, 42, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80, 81, 83, 85, 86, 88, 89, 90, 91, 95, 97, 98, 99, 100, 102, 103, 106, 107, 108, 109, 110, 111, 112, 114, 115, 118, 119, 121, 123, 124, 127, 128, 131, 134, 136, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [7, 53, 77], ⟨79, false, (314657/1000000)⟩⟩, ⟨.polynomial 40, [8, 29, 78], ⟨29, true, (39149/125000)⟩⟩, ⟨.polynomial 41, [53, 31, 94], ⟨357, false, (603017/1000000)⟩⟩, ⟨.polynomial 42, [96, 95, 16], ⟨45, true, (313533/1000000)⟩⟩, ⟨.polynomial 43, [97, 32, 23], ⟨49, true, (30873/100000)⟩⟩, ⟨.polynomial 44, [97, 51, 17], ⟨78, false, (68391/125000)⟩⟩, ⟨.polynomial 45, [21, 94, 66], ⟨18, true, (162711/500000)⟩⟩, ⟨.polynomial 46, [16, 95, 64], ⟨78, true, (28169/100000)⟩⟩]
def state5 : List Endpoint := [⟨78, true, (28169/100000)⟩, ⟨18, true, (162711/500000)⟩, ⟨78, false, (68391/125000)⟩, ⟨49, true, (30873/100000)⟩, ⟨45, true, (313533/1000000)⟩, ⟨357, false, (603017/1000000)⟩, ⟨29, true, (39149/125000)⟩, ⟨79, false, (314657/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [17, 36, 64], ⟨69, true, (291929/1000000)⟩⟩, ⟨.polynomial 48, [23, 87, 13], ⟨258, true, (45087/125000)⟩⟩, ⟨.polynomial 49, [33, 87, 68], ⟨129, true, (4479/15625)⟩⟩, ⟨.polynomial 50, [16, 89, 68], ⟨278, true, (57583/200000)⟩⟩, ⟨.polynomial 51, [90, 14, 15], ⟨289, true, (96047/250000)⟩⟩, ⟨.polynomial 52, [87, 83, 19], ⟨349, true, (152383/500000)⟩⟩, ⟨.polynomial 53, [40, 85, 74], ⟨138, true, (29561/100000)⟩⟩, ⟨.polynomial 54, [80, 26, 76], ⟨146, true, (154197/500000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (154197/500000)⟩, ⟨138, true, (29561/100000)⟩, ⟨349, true, (152383/500000)⟩, ⟨289, true, (96047/250000)⟩, ⟨278, true, (57583/200000)⟩, ⟨129, true, (4479/15625)⟩, ⟨258, true, (45087/125000)⟩, ⟨69, true, (291929/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [81, 26, 75], ⟨148, true, (33119/100000)⟩⟩, ⟨.polynomial 56, [76, 75, 35], ⟨189, true, (363933/1000000)⟩⟩, ⟨.polynomial 57, [11, 52], ⟨13, true, (116931/1000000)⟩⟩, ⟨.polynomial 58, [88, 13], ⟨38, true, (129783/1000000)⟩⟩, ⟨.polynomial 59, [89, 17], ⟨358, true, (5727/50000)⟩⟩, ⟨.polynomial 60, [107], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 61, [97], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,1, false⟩, [76, 100, 51, 30, 77, 68], ⟨17, false, (170489/500000)⟩⟩]
def state7 : List Endpoint := [⟨17, false, (170489/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (5727/50000)⟩, ⟨38, true, (129783/1000000)⟩, ⟨13, true, (116931/1000000)⟩, ⟨189, true, (363933/1000000)⟩, ⟨148, true, (33119/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 2,1, false⟩, [77, 101, 52, 31, 120, 64], ⟨127, false, (335653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [78, 102, 53, 32, 120, 52, 49], ⟨357, true, (1349/6250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [79, 103, 54, 33, 22, 110, 92], ⟨457, true, (14797/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [80, 104, 55, 34, 22, 107], ⟨479, true, (117761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [81, 105, 56, 35, 119, 18, 53], ⟨578, true, (263909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [82, 106, 57, 36, 116, 16], ⟨789, true, (198633/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [77, 94, 118, 38, 128, 116, 115], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [78, 95, 119, 39, 79, 63], ⟨146, false, (659989/1000000)⟩⟩]
def state8 : List Endpoint := [⟨146, false, (659989/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨789, true, (198633/1000000)⟩, ⟨578, true, (263909/1000000)⟩, ⟨479, true, (117761/1000000)⟩, ⟨457, true, (14797/100000)⟩, ⟨357, true, (1349/6250)⟩, ⟨127, false, (335653/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [78, 3, 24, 124, 32, 62], ⟨27, true, (118543/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [79, 4, 25, 125, 79], ⟨78, false, (259793/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [80, 5, 26, 126, 51, 121], ⟨79, true, (21707/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [81, 6, 27, 127, 87, 73, 108], ⟨347, false, (307777/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [82, 7, 28, 128, 87, 15], ⟨357, false, (489651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [83, 8, 29, 129, 87, 72], ⟨378, false, (428517/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [84, 9, 30, 130, 84], ⟨578, false, (100361/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 10, 31, 131, 128, 101, 21], ⟨179, true, (121747/1000000)⟩⟩]
def state9 : List Endpoint := [⟨179, true, (121747/1000000)⟩, ⟨578, false, (100361/200000)⟩, ⟨378, false, (428517/1000000)⟩, ⟨357, false, (489651/1000000)⟩, ⟨347, false, (307777/500000)⟩, ⟨79, true, (21707/200000)⟩, ⟨78, false, (259793/500000)⟩, ⟨27, true, (118543/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨179, true, (121747/1000000)⟩, ⟨578, false, (100361/200000)⟩, ⟨378, false, (428517/1000000)⟩, ⟨357, false, (489651/1000000)⟩, ⟨347, false, (307777/500000)⟩, ⟨79, true, (21707/200000)⟩, ⟨78, false, (259793/500000)⟩, ⟨27, true, (118543/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨789, true, (198633/1000000)⟩, ⟨578, true, (263909/1000000)⟩, ⟨479, true, (117761/1000000)⟩, ⟨457, true, (14797/100000)⟩, ⟨357, true, (1349/6250)⟩, ⟨127, false, (335653/1000000)⟩, ⟨17, false, (170489/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (129783/1000000)⟩, ⟨13, true, (116931/1000000)⟩, ⟨148, true, (33119/100000)⟩, ⟨146, true, (154197/500000)⟩, ⟨138, true, (29561/100000)⟩, ⟨349, true, (152383/500000)⟩, ⟨278, true, (57583/200000)⟩, ⟨129, true, (4479/15625)⟩, ⟨69, true, (291929/1000000)⟩, ⟨78, true, (28169/100000)⟩, ⟨18, true, (162711/500000)⟩, ⟨49, true, (30873/100000)⟩, ⟨45, true, (313533/1000000)⟩, ⟨29, true, (39149/125000)⟩, ⟨79, false, (314657/1000000)⟩, ⟨25, true, (166631/500000)⟩, ⟨379, true, (14679/125000)⟩, ⟨269, true, (160663/1000000)⟩, ⟨67, true, (9569/100000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨257, true, (123309/1000000)⟩, ⟨59, true, (10859/100000)⟩, ⟨489, true, (54591/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (6291/62500)⟩, ⟨359, true, (132177/1000000)⟩, ⟨136, true, (10961/100000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (164508751151461/251000000000000)⟩, ⟨138, false, (164508751151461/251000000000000)⟩, ⟨358, false, (464017/1000000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨25, false, (34125678644203/50200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 28, 29, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 49, 54, 56, 57, 60, 61, 62, 63, 64, 66, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 114, 115, 116, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [6, 69, 95, 37, 33, 59], ⟨69, false, (12381/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [7, 70, 96, 38, 32, 14, 79], ⟨456, true, (142311/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [8, 71, 97, 39, 32, 14, 43], ⟨469, true, (73217/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 72, 98, 40, 101, 14], ⟨568, true, (85727/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [10, 73, 99, 41, 98, 14], ⟨689, true, (159771/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 1,9, false⟩, [64, 0, 32, 100, 65, 52], ⟨169, false, (114003/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [63, 81, 93, 96, 40, 37, 104], ⟨56, true, (14797/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [64, 82, 94, 97, 14, 107, 35], ⟨67, true, (123187/1000000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (123187/1000000)⟩, ⟨56, true, (14797/40000)⟩, ⟨169, false, (114003/200000)⟩, ⟨689, true, (159771/1000000)⟩, ⟨568, true, (85727/500000)⟩, ⟨469, true, (73217/500000)⟩, ⟨456, true, (142311/1000000)⟩, ⟨69, false, (12381/20000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [65, 83, 95, 98, 47, 21, 19], ⟨567, true, (36649/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [66, 84, 96, 99, 95, 21, 19], ⟨679, true, (111373/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [65, 10, 96, 54, 103, 94, 34], ⟨347, true, (352213/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [66, 11, 97, 55, 20, 57, 91], ⟨367, true, (100717/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [67, 12, 98, 56, 102, 34, 9], ⟨467, true, (69083/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [68, 13, 99, 57, 102, 34, 54], ⟨478, true, (182631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [67, 90, 56, 3, 107, 32], ⟨237, true, (75183/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 91, 57, 4, 60, 92, 88], ⟨579, true, (24289/250000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (24289/250000)⟩, ⟨237, true, (75183/500000)⟩, ⟨478, true, (182631/1000000)⟩, ⟨467, true, (69083/500000)⟩, ⟨367, true, (100717/1000000)⟩, ⟨347, true, (352213/1000000)⟩, ⟨679, true, (111373/1000000)⟩, ⟨567, true, (36649/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [20, 3, 4, 99, 100, 58], ⟨136, true, (32927/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [69, 14, 97, 100, 122, 121, 49], ⟨26, true, (6349/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [70, 15, 98, 101, 36, 109, 44], ⟨126, true, (77203/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [21, 88, 100, 7, 39, 116, 48], ⟨16, true, (152821/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [22, 89, 101, 8, 44, 32, 61], ⟨469, true, (15349/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [23, 90, 102, 9, 72, 22], ⟨568, false, (187831/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [71, 17, 102, 103, 7, 47, 108], ⟨267, true, (134641/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [31, 95, 10, 99, 116, 41, 32], ⟨237, true, (173073/1000000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (173073/1000000)⟩, ⟨267, true, (134641/1000000)⟩, ⟨568, false, (187831/500000)⟩, ⟨469, true, (15349/100000)⟩, ⟨16, true, (152821/1000000)⟩, ⟨126, true, (77203/250000)⟩, ⟨26, true, (6349/50000)⟩, ⟨136, true, (32927/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [32, 96, 11, 100, 115, 5], ⟨127, true, (119041/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [73, 95, 11, 101, 109, 48], ⟨137, true, (7639/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [20, 16, 26, 98, 129, 8, 58], ⟨27, true, (68091/500000)⟩⟩, ⟨.polynomial 62, [0, 126, 66], ⟨25, true, (352491/1000000)⟩⟩, ⟨.polynomial 0, [1, 33, 114], ⟨29, true, (337717/1000000)⟩⟩, ⟨.polynomial 0, [95, 34, 115], ⟨27, false, (12923/40000)⟩⟩, ⟨.polynomial 63, [130, 129, 43], ⟨45, true, (33397/100000)⟩⟩, ⟨.polynomial 64, [11, 126, 102], ⟨18, true, (338821/1000000)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (338821/1000000)⟩, ⟨45, true, (33397/100000)⟩, ⟨27, false, (12923/40000)⟩, ⟨29, true, (337717/1000000)⟩, ⟨25, true, (352491/1000000)⟩, ⟨27, true, (68091/500000)⟩, ⟨137, true, (7639/62500)⟩, ⟨127, true, (119041/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨18, true, (338821/1000000)⟩, ⟨45, true, (33397/100000)⟩, ⟨27, false, (12923/40000)⟩, ⟨29, true, (337717/1000000)⟩, ⟨25, true, (352491/1000000)⟩, ⟨137, true, (7639/62500)⟩, ⟨127, true, (119041/1000000)⟩, ⟨237, true, (173073/1000000)⟩, ⟨267, true, (134641/1000000)⟩, ⟨568, false, (187831/500000)⟩, ⟨469, true, (15349/100000)⟩, ⟨126, true, (77203/250000)⟩, ⟨26, true, (6349/50000)⟩, ⟨136, true, (32927/250000)⟩, ⟨579, true, (24289/250000)⟩, ⟨478, true, (182631/1000000)⟩, ⟨467, true, (69083/500000)⟩, ⟨367, true, (100717/1000000)⟩, ⟨347, true, (352213/1000000)⟩, ⟨679, true, (111373/1000000)⟩, ⟨567, true, (36649/250000)⟩, ⟨67, true, (123187/1000000)⟩, ⟨56, true, (14797/40000)⟩, ⟨689, true, (159771/1000000)⟩, ⟨568, true, (85727/500000)⟩, ⟨456, true, (142311/1000000)⟩, ⟨69, false, (12381/20000)⟩, ⟨179, true, (121747/1000000)⟩, ⟨378, false, (428517/1000000)⟩, ⟨357, false, (489651/1000000)⟩, ⟨78, false, (259793/500000)⟩, ⟨236, true, (28993/250000)⟩, ⟨789, true, (198633/1000000)⟩, ⟨578, true, (263909/1000000)⟩, ⟨357, true, (1349/6250)⟩, ⟨127, false, (335653/1000000)⟩, ⟨17, false, (170489/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (129783/1000000)⟩, ⟨379, true, (14679/125000)⟩, ⟨269, true, (160663/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨59, true, (10859/100000)⟩, ⟨149, true, (2259/20000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (164508751151461/251000000000000)⟩, ⟨138, false, (164508751151461/251000000000000)⟩, ⟨358, false, (464017/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨25, false, (34125678644203/50200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 34, 35, 38, 41, 42, 43, 46, 47, 48, 49, 50, 51, 67, 68, 70, 72, 75, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 65, [21, 90, 65], ⟨78, true, (309187/1000000)⟩⟩, ⟨.polynomial 66, [32, 87, 80], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 67, [44, 85, 26], ⟨258, true, (396113/1000000)⟩⟩, ⟨.polynomial 68, [14, 86, 70], ⟨128, true, (123703/250000)⟩⟩, ⟨.polynomial 69, [10, 86, 31], ⟨129, true, (83447/250000)⟩⟩, ⟨.polynomial 70, [13, 88, 70], ⟨278, true, (320641/1000000)⟩⟩, ⟨.polynomial 71, [89, 47, 29], ⟨289, true, (206717/500000)⟩⟩, ⟨.polynomial 72, [86, 83, 17], ⟨349, true, (33949/100000)⟩⟩]
def state14 : List Endpoint := [⟨349, true, (33949/100000)⟩, ⟨289, true, (206717/500000)⟩, ⟨278, true, (320641/1000000)⟩, ⟨129, true, (83447/250000)⟩, ⟨128, true, (123703/250000)⟩, ⟨258, true, (396113/1000000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (309187/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [21, 85, 75], ⟨138, true, (79427/250000)⟩⟩, ⟨.polynomial 73, [14, 49, 36], ⟨139, true, (361403/1000000)⟩⟩, ⟨.polynomial 74, [27, 87, 75], ⟨378, true, (286717/1000000)⟩⟩, ⟨.polynomial 75, [83, 27, 79], ⟨146, true, (162083/500000)⟩⟩, ⟨.polynomial 76, [84, 27, 78], ⟨148, true, (368631/1000000)⟩⟩, ⟨.polynomial 77, [83, 33, 81], ⟨156, true, (83149/250000)⟩⟩, ⟨.polynomial 78, [84, 47, 80], ⟨158, true, (449909/1000000)⟩⟩, ⟨.polynomial 79, [83, 42, 34], ⟨169, true, (8153/25000)⟩⟩]
def state15 : List Endpoint := [⟨169, true, (8153/25000)⟩, ⟨158, true, (449909/1000000)⟩, ⟨156, true, (83149/250000)⟩, ⟨148, true, (368631/1000000)⟩, ⟨146, true, (162083/500000)⟩, ⟨378, true, (286717/1000000)⟩, ⟨139, true, (361403/1000000)⟩, ⟨138, true, (79427/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [82, 43, 48], ⟨189, true, (20669/50000)⟩⟩, ⟨.polynomial 2, [116, 106, 20, 56, 76], ⟨28, true, (129117/1000000)⟩⟩, ⟨.polynomial 81, [111, 109, 61, 18, 73], ⟨15, true, (115613/1000000)⟩⟩, ⟨.polynomial 4, [113, 108, 62, 18, 76], ⟨79, true, (55971/500000)⟩⟩, ⟨.polynomial 82, [18, 98, 58, 101, 69], ⟨235, true, (223971/1000000)⟩⟩, ⟨.polynomial 83, [19, 11, 59, 13, 70], ⟨239, true, (9303/40000)⟩⟩, ⟨.polynomial 84, [96, 66, 95, 9, 59], ⟨489, true, (73181/500000)⟩⟩, ⟨.polynomial 85, [27, 97, 24, 20, 80], ⟨245, true, (188331/1000000)⟩⟩]
def state16 : List Endpoint := [⟨245, true, (188331/1000000)⟩, ⟨489, true, (73181/500000)⟩, ⟨239, true, (9303/40000)⟩, ⟨235, true, (223971/1000000)⟩, ⟨79, true, (55971/500000)⟩, ⟨15, true, (115613/1000000)⟩, ⟨28, true, (129117/1000000)⟩, ⟨189, true, (20669/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [25, 93, 5, 97, 61], ⟨59, true, (136637/1000000)⟩⟩, ⟨.polynomial 87, [1, 94, 109, 98, 62], ⟨259, true, (32393/200000)⟩⟩, ⟨.polynomial 10, [107, 95, 104, 99, 63], ⟨359, true, (12527/62500)⟩⟩, ⟨.polynomial 88, [52, 96, 100, 13, 64], ⟨569, true, (72167/500000)⟩⟩, ⟨.polynomial 89, [102, 97, 101, 13, 65], ⟨589, true, (165001/1000000)⟩⟩, ⟨.polynomial 90, [127, 109, 125, 67, 83], ⟨13, true, (81223/500000)⟩⟩, ⟨.polynomial 91, [52, 97, 120, 16, 39], ⟨16, true, (86959/500000)⟩⟩, ⟨.polynomial 92, [53, 96, 121, 51, 40], ⟨67, true, (127871/1000000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (127871/1000000)⟩, ⟨16, true, (86959/500000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (165001/1000000)⟩, ⟨569, true, (72167/500000)⟩, ⟨359, true, (12527/62500)⟩, ⟨259, true, (32393/200000)⟩, ⟨59, true, (136637/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [31, 114, 12, 26, 34], ⟨789, true, (2001/10000)⟩⟩, ⟨.polynomial 94, [123, 0, 122, 98, 63], ⟨689, true, (160033/1000000)⟩⟩, ⟨.polynomial 20, [41, 9, 116, 131, 12, 128, 98], ⟨379, true, (13993/100000)⟩⟩, ⟨.polynomial 95, [29, 10, 28, 129, 117, 128, 99], ⟨789, true, (215951/1000000)⟩⟩, ⟨.polynomial 96, [54, 11, 1, 37, 28, 130, 97], ⟨479, true, (28849/200000)⟩⟩, ⟨.polynomial 97, [103, 134, 26, 18, 28, 131, 94], ⟨137, true, (128399/1000000)⟩⟩, ⟨.polynomial 98, [104, 41, 32, 129, 34, 18, 93], ⟨127, true, (2661/20000)⟩⟩, ⟨.polynomial 25, [40, 122, 113, 51, 132, 125, 97], ⟨256, true, (28529/200000)⟩⟩]
def state18 : List Endpoint := [⟨256, true, (28529/200000)⟩, ⟨127, true, (2661/20000)⟩, ⟨137, true, (128399/1000000)⟩, ⟨479, true, (28849/200000)⟩, ⟨789, true, (215951/1000000)⟩, ⟨379, true, (13993/100000)⟩, ⟨689, true, (160033/1000000)⟩, ⟨789, true, (2001/10000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨256, true, (28529/200000)⟩, ⟨127, true, (2661/20000)⟩, ⟨137, true, (128399/1000000)⟩, ⟨479, true, (28849/200000)⟩, ⟨789, true, (215951/1000000)⟩, ⟨379, true, (13993/100000)⟩, ⟨689, true, (160033/1000000)⟩, ⟨67, true, (127871/1000000)⟩, ⟨16, true, (86959/500000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (165001/1000000)⟩, ⟨569, true, (72167/500000)⟩, ⟨359, true, (12527/62500)⟩, ⟨259, true, (32393/200000)⟩, ⟨59, true, (136637/1000000)⟩, ⟨245, true, (188331/1000000)⟩, ⟨489, true, (73181/500000)⟩, ⟨235, true, (223971/1000000)⟩, ⟨79, true, (55971/500000)⟩, ⟨28, true, (129117/1000000)⟩, ⟨189, true, (20669/50000)⟩, ⟨169, true, (8153/25000)⟩, ⟨158, true, (449909/1000000)⟩, ⟨148, true, (368631/1000000)⟩, ⟨146, true, (162083/500000)⟩, ⟨378, true, (286717/1000000)⟩, ⟨349, true, (33949/100000)⟩, ⟨289, true, (206717/500000)⟩, ⟨129, true, (83447/250000)⟩, ⟨128, true, (123703/250000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (309187/1000000)⟩, ⟨18, true, (338821/1000000)⟩, ⟨45, true, (33397/100000)⟩, ⟨27, false, (12923/40000)⟩, ⟨29, true, (337717/1000000)⟩, ⟨25, true, (352491/1000000)⟩, ⟨568, false, (187831/500000)⟩, ⟨579, true, (24289/250000)⟩, ⟨478, true, (182631/1000000)⟩, ⟨467, true, (69083/500000)⟩, ⟨367, true, (100717/1000000)⟩, ⟨347, true, (352213/1000000)⟩, ⟨56, true, (14797/40000)⟩, ⟨456, true, (142311/1000000)⟩, ⟨69, false, (12381/20000)⟩, ⟨179, true, (121747/1000000)⟩, ⟨378, false, (428517/1000000)⟩, ⟨357, false, (489651/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨357, true, (1349/6250)⟩, ⟨127, false, (335653/1000000)⟩, ⟨17, false, (170489/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (164508751151461/251000000000000)⟩, ⟨138, false, (164508751151461/251000000000000)⟩, ⟨358, false, (464017/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 27, 28, 29, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 49, 54, 55, 56, 57, 58, 62, 65, 66, 67, 68, 69, 71, 74, 75, 76, 77, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 119, 120, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138, 139] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 27, [98, 27, 31, 13, 97, 87, 71], ⟨578, true, (4559/15625)⟩⟩, ⟨.polynomial 99, [30, 84, 21, 50, 29, 85, 61], ⟨136, true, (142613/1000000)⟩⟩, ⟨.polynomial 100, [84, 7, 79, 44, 82, 4, 50], ⟨149, true, (63289/500000)⟩⟩, ⟨.polynomial 31, [39, 81, 100, 93, 22, 47, 65], ⟨46, true, (70073/500000)⟩⟩, ⟨.polynomial 101, [36, 42, 24, 102, 99, 3, 69], ⟨157, true, (112377/1000000)⟩⟩, ⟨.polynomial 32, [92, 37, 23, 34, 40, 79, 60], ⟨27, true, (171461/1000000)⟩⟩, ⟨.polynomial 102, [44, 35, 93, 28, 19, 80, 61], ⟨257, true, (76071/500000)⟩⟩, ⟨.polynomial 33, [92, 27, 90, 30, 33, 82, 64], ⟨469, true, (31827/200000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (31827/200000)⟩, ⟨257, true, (76071/500000)⟩, ⟨27, true, (171461/1000000)⟩, ⟨157, true, (112377/1000000)⟩, ⟨46, true, (70073/500000)⟩, ⟨149, true, (63289/500000)⟩, ⟨136, true, (142613/1000000)⟩, ⟨578, true, (4559/15625)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [38, 84, 99, 49, 62, 48, 67], ⟨267, true, (137609/1000000)⟩⟩, ⟨.polynomial 35, [45, 82, 2, 103, 107, 97, 43], ⟨568, true, (172033/1000000)⟩⟩, ⟨.polynomial 103, [110, 83, 60, 104, 108, 94, 47], ⟨37, true, (104573/500000)⟩⟩, ⟨.polynomial 37, [41, 32, 102, 94, 65, 3, 70], ⟨269, true, (5497/25000)⟩⟩, ⟨.polynomial 104, [97, 16, 95, 51, 38, 85, 59], ⟨469, true, (160181/1000000)⟩⟩, ⟨.polynomial 38, [43, 59, 99, 100, 67, 16, 77], ⟨379, true, (20187/125000)⟩⟩, ⟨.polynomial 39, [8, 112, 7], ⟨25, true, (416603/1000000)⟩⟩, ⟨.polynomial 40, [9, 86, 102], ⟨79, false, (260149/1000000)⟩⟩]
def state20 : List Endpoint := [⟨79, false, (260149/1000000)⟩, ⟨25, true, (416603/1000000)⟩, ⟨379, true, (20187/125000)⟩, ⟨469, true, (160181/1000000)⟩, ⟨269, true, (5497/25000)⟩, ⟨37, true, (104573/500000)⟩, ⟨568, true, (172033/1000000)⟩, ⟨267, true, (137609/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [10, 34, 103], ⟨29, true, (376403/1000000)⟩⟩, ⟨.polynomial 105, [13, 111, 95], ⟨48, true, (163073/500000)⟩⟩, ⟨.polynomial 43, [117, 36, 21], ⟨49, true, (349187/1000000)⟩⟩, ⟨.polynomial 44, [117, 86, 18], ⟨78, false, (491719/1000000)⟩⟩, ⟨.polynomial 45, [28, 114, 95], ⟨18, true, (179959/500000)⟩⟩, ⟨.polynomial 106, [73, 1, 95], ⟨18, false, (739697/1000000)⟩⟩, ⟨.polynomial 46, [29, 116, 95], ⟨78, true, (313871/1000000)⟩⟩, ⟨.polynomial 48, [23, 111, 13], ⟨258, true, (203839/500000)⟩⟩]
def state21 : List Endpoint := [⟨258, true, (203839/500000)⟩, ⟨78, true, (313871/1000000)⟩, ⟨18, false, (739697/1000000)⟩, ⟨18, true, (179959/500000)⟩, ⟨78, false, (491719/1000000)⟩, ⟨49, true, (349187/1000000)⟩, ⟨48, true, (163073/500000)⟩, ⟨29, true, (376403/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨258, true, (203839/500000)⟩, ⟨78, true, (313871/1000000)⟩, ⟨18, false, (739697/1000000)⟩, ⟨18, true, (179959/500000)⟩, ⟨78, false, (491719/1000000)⟩, ⟨49, true, (349187/1000000)⟩, ⟨48, true, (163073/500000)⟩, ⟨29, true, (376403/1000000)⟩, ⟨79, false, (260149/1000000)⟩, ⟨25, true, (416603/1000000)⟩, ⟨379, true, (20187/125000)⟩, ⟨469, true, (160181/1000000)⟩, ⟨269, true, (5497/25000)⟩, ⟨37, true, (104573/500000)⟩, ⟨267, true, (137609/1000000)⟩, ⟨257, true, (76071/500000)⟩, ⟨27, true, (171461/1000000)⟩, ⟨157, true, (112377/1000000)⟩, ⟨46, true, (70073/500000)⟩, ⟨149, true, (63289/500000)⟩, ⟨136, true, (142613/1000000)⟩, ⟨256, true, (28529/200000)⟩, ⟨127, true, (2661/20000)⟩, ⟨137, true, (128399/1000000)⟩, ⟨479, true, (28849/200000)⟩, ⟨789, true, (215951/1000000)⟩, ⟨689, true, (160033/1000000)⟩, ⟨67, true, (127871/1000000)⟩, ⟨16, true, (86959/500000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (165001/1000000)⟩, ⟨569, true, (72167/500000)⟩, ⟨359, true, (12527/62500)⟩, ⟨59, true, (136637/1000000)⟩, ⟨245, true, (188331/1000000)⟩, ⟨489, true, (73181/500000)⟩, ⟨235, true, (223971/1000000)⟩, ⟨79, true, (55971/500000)⟩, ⟨148, true, (368631/1000000)⟩, ⟨146, true, (162083/500000)⟩, ⟨378, true, (286717/1000000)⟩, ⟨128, true, (123703/250000)⟩, ⟨234, true, (75493/250000)⟩, ⟨45, true, (33397/100000)⟩, ⟨56, true, (14797/40000)⟩, ⟨69, false, (12381/20000)⟩, ⟨179, true, (121747/1000000)⟩, ⟨127, false, (335653/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (164508751151461/251000000000000)⟩, ⟨358, false, (464017/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 47, 48, 49, 53, 54, 57, 67, 69, 70, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 49, [22, 79, 46], ⟨129, true, (347797/1000000)⟩⟩, ⟨.polynomial 50, [15, 81, 68], ⟨278, true, (323609/1000000)⟩⟩, ⟨.polynomial 51, [82, 14, 28], ⟨289, true, (472913/1000000)⟩⟩, ⟨.polynomial 52, [80, 78, 14], ⟨349, true, (346181/1000000)⟩⟩, ⟨.polynomial 56, [72, 50, 29], ⟨189, true, (215349/500000)⟩⟩, ⟨.polynomial 107, [12, 50], ⟨26, true, (148629/1000000)⟩⟩, ⟨.polynomial 58, [46, 10], ⟨38, true, (74451/500000)⟩⟩, ⟨.polynomial 108, [56, 54], ⟨237, true, (93729/500000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (93729/500000)⟩, ⟨38, true, (74451/500000)⟩, ⟨26, true, (148629/1000000)⟩, ⟨189, true, (215349/500000)⟩, ⟨349, true, (346181/1000000)⟩, ⟨289, true, (472913/1000000)⟩, ⟨278, true, (323609/1000000)⟩, ⟨129, true, (347797/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [50], ⟨123, true, (75493/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,1, false⟩, [74, 88, 46, 25, 75, 69], ⟨17, false, (339663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,1, false⟩, [75, 89, 47, 26, 103, 65], ⟨127, false, (4079/12500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [76, 90, 48, 27, 103, 47, 43], ⟨357, true, (264939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [77, 91, 49, 28, 55, 46, 85], ⟨457, true, (156059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [78, 92, 50, 29, 19, 94, 48], ⟨478, true, (41307/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [79, 93, 51, 30, 58, 35, 45], ⟨567, true, (2867/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [80, 94, 52, 31, 104, 15, 45], ⟨578, true, (310561/1000000)⟩⟩]
def state23 : List Endpoint := [⟨578, true, (310561/1000000)⟩, ⟨567, true, (2867/15625)⟩, ⟨478, true, (41307/200000)⟩, ⟨457, true, (156059/1000000)⟩, ⟨357, true, (264939/1000000)⟩, ⟨127, false, (4079/12500)⟩, ⟨17, false, (339663/1000000)⟩, ⟨123, true, (75493/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [81, 95, 53, 32, 101, 13], ⟨789, true, (223939/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [78, 1, 18, 107, 78], ⟨57, false, (252063/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [79, 2, 19, 108, 79], ⟨78, false, (236467/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [80, 3, 20, 109, 52, 104], ⟨79, true, (61283/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [81, 4, 21, 110, 83, 72], ⟨378, false, (106909/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [82, 5, 22, 111, 82], ⟨578, false, (58703/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [83, 6, 23, 112, 109, 93, 17], ⟨179, true, (128831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [25, 92, 109, 51, 117, 14, 107], ⟨236, true, (119273/1000000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (119273/1000000)⟩, ⟨179, true, (128831/1000000)⟩, ⟨578, false, (58703/125000)⟩, ⟨378, false, (106909/250000)⟩, ⟨79, true, (61283/500000)⟩, ⟨78, false, (236467/500000)⟩, ⟨57, false, (252063/1000000)⟩, ⟨789, true, (223939/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [5, 91, 110, 51, 6, 85], ⟨56, false, (116269/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,7, false⟩, [6, 92, 111, 52, 6], ⟨67, false, (143467/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [7, 93, 112, 53, 34, 85], ⟨69, false, (72867/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [8, 94, 113, 54, 34, 106, 81], ⟨269, false, (439473/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 95, 114, 55, 71, 15, 102], ⟨456, true, (30557/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [10, 96, 115, 56, 35, 15], ⟨468, true, (26187/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [11, 97, 116, 57, 35, 54, 65], ⟨469, true, (92559/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [12, 98, 117, 58, 120, 15], ⟨568, true, (197541/1000000)⟩⟩]
def state25 : List Endpoint := [⟨568, true, (197541/1000000)⟩, ⟨469, true, (92559/500000)⟩, ⟨468, true, (26187/250000)⟩, ⟨456, true, (30557/200000)⟩, ⟨269, false, (439473/1000000)⟩, ⟨69, false, (72867/125000)⟩, ⟨67, false, (143467/500000)⟩, ⟨56, false, (116269/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨568, true, (197541/1000000)⟩, ⟨469, true, (92559/500000)⟩, ⟨468, true, (26187/250000)⟩, ⟨456, true, (30557/200000)⟩, ⟨269, false, (439473/1000000)⟩, ⟨69, false, (72867/125000)⟩, ⟨67, false, (143467/500000)⟩, ⟨56, false, (116269/200000)⟩, ⟨236, true, (119273/1000000)⟩, ⟨179, true, (128831/1000000)⟩, ⟨578, false, (58703/125000)⟩, ⟨378, false, (106909/250000)⟩, ⟨79, true, (61283/500000)⟩, ⟨78, false, (236467/500000)⟩, ⟨789, true, (223939/1000000)⟩, ⟨578, true, (310561/1000000)⟩, ⟨567, true, (2867/15625)⟩, ⟨457, true, (156059/1000000)⟩, ⟨357, true, (264939/1000000)⟩, ⟨127, false, (4079/12500)⟩, ⟨17, false, (339663/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨237, true, (93729/500000)⟩, ⟨38, true, (74451/500000)⟩, ⟨26, true, (148629/1000000)⟩, ⟨349, true, (346181/1000000)⟩, ⟨278, true, (323609/1000000)⟩, ⟨129, true, (347797/1000000)⟩, ⟨78, true, (313871/1000000)⟩, ⟨18, true, (179959/500000)⟩, ⟨49, true, (349187/1000000)⟩, ⟨29, true, (376403/1000000)⟩, ⟨25, true, (416603/1000000)⟩, ⟨379, true, (20187/125000)⟩, ⟨269, true, (5497/25000)⟩, ⟨37, true, (104573/500000)⟩, ⟨257, true, (76071/500000)⟩, ⟨27, true, (171461/1000000)⟩, ⟨157, true, (112377/1000000)⟩, ⟨46, true, (70073/500000)⟩, ⟨149, true, (63289/500000)⟩, ⟨136, true, (142613/1000000)⟩, ⟨256, true, (28529/200000)⟩, ⟨127, true, (2661/20000)⟩, ⟨137, true, (128399/1000000)⟩, ⟨479, true, (28849/200000)⟩, ⟨67, true, (127871/1000000)⟩, ⟨13, true, (81223/500000)⟩, ⟨359, true, (12527/62500)⟩, ⟨59, true, (136637/1000000)⟩, ⟨489, true, (73181/500000)⟩, ⟨148, true, (368631/1000000)⟩, ⟨146, true, (162083/500000)⟩, ⟨128, true, (123703/250000)⟩, ⟨234, true, (75493/250000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (164508751151461/251000000000000)⟩, ⟨358, false, (464017/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 33, 35, 37, 39, 41, 42, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 59, 61, 64, 65, 67, 70, 71, 73, 74, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 126] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [13, 69, 88, 46, 87, 14], ⟨689, true, (180507/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [63, 3, 83, 85, 38, 93, 29], ⟨67, true, (5463/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [64, 4, 84, 86, 33, 32, 89], ⟨69, true, (201047/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [65, 5, 85, 87, 84, 48, 17], ⟨679, true, (118671/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [64, 13, 85, 47, 58, 84, 29], ⟨347, true, (377233/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [65, 14, 86, 48, 13, 46, 82], ⟨367, true, (107217/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [66, 15, 87, 49, 90, 58, 7], ⟨467, true, (152999/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [67, 16, 88, 50, 90, 58, 57], ⟨478, true, (213479/1000000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (213479/1000000)⟩, ⟨467, true, (152999/1000000)⟩, ⟨367, true, (107217/1000000)⟩, ⟨347, true, (377233/1000000)⟩, ⟨679, true, (118671/1000000)⟩, ⟨69, true, (201047/500000)⟩, ⟨67, true, (5463/40000)⟩, ⟨689, true, (180507/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [67, 82, 52, 3, 56, 83, 81], ⟨579, true, (104399/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [20, 78, 87, 3, 56, 99, 38], ⟨16, true, (10939/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [21, 79, 88, 4, 35, 55, 60], ⟨469, true, (188691/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [22, 80, 89, 5, 69, 21], ⟨568, false, (350661/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [69, 11, 89, 90, 33, 65, 39], ⟨126, true, (335837/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [70, 12, 90, 91, 35, 39, 94], ⟨267, true, (18967/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,1, true⟩, [70, 28, 23, 84, 67, 41], ⟨127, true, (2176/15625)⟩⟩, ⟨.polynomial 0, [52, 27, 96], ⟨29, true, (387027/1000000)⟩⟩]
def state27 : List Endpoint := [⟨29, true, (387027/1000000)⟩, ⟨127, true, (2176/15625)⟩, ⟨267, true, (18967/125000)⟩, ⟨126, true, (335837/1000000)⟩, ⟨568, false, (350661/1000000)⟩, ⟨469, true, (188691/1000000)⟩, ⟨16, true, (10939/62500)⟩, ⟨579, true, (104399/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 0, [84, 28, 97], ⟨27, false, (77261/250000)⟩⟩, ⟨.polynomial 109, [52, 108, 35], ⟨35, true, (113417/200000)⟩⟩, ⟨.polynomial 63, [110, 109, 35], ⟨45, true, (342059/1000000)⟩⟩, ⟨.polynomial 110, [58, 107, 21], ⟨48, true, (168947/500000)⟩⟩, ⟨.polynomial 111, [111, 18, 36], ⟨56, true, (413063/1000000)⟩⟩, ⟨.polynomial 112, [112, 49, 36], ⟨58, true, (89679/125000)⟩⟩, ⟨.polynomial 64, [12, 110, 93], ⟨18, true, (5641/15625)⟩⟩, ⟨.polynomial 65, [21, 111, 92], ⟨78, true, (12903/40000)⟩⟩]
def state28 : List Endpoint := [⟨78, true, (12903/40000)⟩, ⟨18, true, (5641/15625)⟩, ⟨58, true, (89679/125000)⟩, ⟨56, true, (413063/1000000)⟩, ⟨48, true, (168947/500000)⟩, ⟨45, true, (342059/1000000)⟩, ⟨35, true, (113417/200000)⟩, ⟨27, false, (77261/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨78, true, (12903/40000)⟩, ⟨18, true, (5641/15625)⟩, ⟨58, true, (89679/125000)⟩, ⟨56, true, (413063/1000000)⟩, ⟨48, true, (168947/500000)⟩, ⟨45, true, (342059/1000000)⟩, ⟨35, true, (113417/200000)⟩, ⟨27, false, (77261/250000)⟩, ⟨29, true, (387027/1000000)⟩, ⟨127, true, (2176/15625)⟩, ⟨267, true, (18967/125000)⟩, ⟨126, true, (335837/1000000)⟩, ⟨568, false, (350661/1000000)⟩, ⟨469, true, (188691/1000000)⟩, ⟨579, true, (104399/1000000)⟩, ⟨478, true, (213479/1000000)⟩, ⟨467, true, (152999/1000000)⟩, ⟨367, true, (107217/1000000)⟩, ⟨347, true, (377233/1000000)⟩, ⟨679, true, (118671/1000000)⟩, ⟨69, true, (201047/500000)⟩, ⟨689, true, (180507/1000000)⟩, ⟨568, true, (197541/1000000)⟩, ⟨456, true, (30557/200000)⟩, ⟨269, false, (439473/1000000)⟩, ⟨69, false, (72867/125000)⟩, ⟨67, false, (143467/500000)⟩, ⟨56, false, (116269/200000)⟩, ⟨236, true, (119273/1000000)⟩, ⟨179, true, (128831/1000000)⟩, ⟨78, false, (236467/500000)⟩, ⟨789, true, (223939/1000000)⟩, ⟨578, true, (310561/1000000)⟩, ⟨567, true, (2867/15625)⟩, ⟨127, false, (4079/12500)⟩, ⟨17, false, (339663/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (74451/500000)⟩, ⟨26, true, (148629/1000000)⟩, ⟨25, true, (416603/1000000)⟩, ⟨379, true, (20187/125000)⟩, ⟨269, true, (5497/25000)⟩, ⟨257, true, (76071/500000)⟩, ⟨157, true, (112377/1000000)⟩, ⟨149, true, (63289/500000)⟩, ⟨256, true, (28529/200000)⟩, ⟨59, true, (136637/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (164508751151461/251000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 27, 28, 29, 30, 31, 32, 33, 37, 38, 39, 40, 43, 44, 45, 47, 48, 56, 57, 58, 60, 62, 64, 66, 73, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 66, [28, 74, 70], ⟨234, true, (305273/1000000)⟩⟩, ⟨.polynomial 113, [43, 10, 44], ⟨125, true, (403783/1000000)⟩⟩, ⟨.polynomial 67, [47, 75, 24], ⟨258, true, (216593/500000)⟩⟩, ⟨.polynomial 68, [14, 76, 65], ⟨128, true, (521837/1000000)⟩⟩, ⟨.polynomial 71, [77, 45, 25], ⟨289, true, (493387/1000000)⟩⟩, ⟨.polynomial 72, [75, 73, 18], ⟨349, true, (374691/1000000)⟩⟩, ⟨.polynomial 74, [23, 75, 66], ⟨378, true, (293217/1000000)⟩⟩, ⟨.polynomial 75, [72, 23, 70], ⟨146, true, (338999/1000000)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (338999/1000000)⟩, ⟨378, true, (293217/1000000)⟩, ⟨349, true, (374691/1000000)⟩, ⟨289, true, (493387/1000000)⟩, ⟨128, true, (521837/1000000)⟩, ⟨258, true, (216593/500000)⟩, ⟨125, true, (403783/1000000)⟩, ⟨234, true, (305273/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 76, [73, 23, 69], ⟨148, true, (399479/1000000)⟩⟩, ⟨.polynomial 77, [52, 42, 72], ⟨156, true, (77773/200000)⟩⟩, ⟨.polynomial 78, [53, 42, 71], ⟨158, true, (257969/500000)⟩⟩, ⟨.polynomial 79, [74, 40, 30], ⟨169, true, (170251/500000)⟩⟩, ⟨.polynomial 80, [73, 41, 43], ⟨189, true, (44577/100000)⟩⟩, ⟨.polynomial 114, [95, 15, 52, 50, 71], ⟨28, true, (9181/62500)⟩⟩, ⟨.polynomial 81, [16, 93, 60, 15, 69], ⟨15, true, (66201/500000)⟩⟩, ⟨.polynomial 4, [95, 92, 61, 15, 71], ⟨79, true, (61961/500000)⟩⟩]
def state30 : List Endpoint := [⟨79, true, (61961/500000)⟩, ⟨15, true, (66201/500000)⟩, ⟨28, true, (9181/62500)⟩, ⟨189, true, (44577/100000)⟩, ⟨169, true, (170251/500000)⟩, ⟨158, true, (257969/500000)⟩, ⟨156, true, (77773/200000)⟩, ⟨148, true, (399479/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 84, [83, 60, 82, 7, 63], ⟨489, true, (3997/25000)⟩⟩, ⟨.polynomial 85, [56, 84, 22, 14, 73], ⟨245, true, (213257/1000000)⟩⟩, ⟨.polynomial 86, [23, 82, 3, 84, 65], ⟨59, true, (72099/500000)⟩⟩, ⟨.polynomial 87, [1, 83, 17, 85, 66], ⟨259, true, (187531/1000000)⟩⟩, ⟨.polynomial 88, [43, 84, 86, 10, 67], ⟨569, true, (164619/1000000)⟩⟩, ⟨.polynomial 89, [88, 85, 87, 10, 68], ⟨589, true, (185069/1000000)⟩⟩, ⟨.polynomial 115, [60, 82, 100, 32, 48], ⟨268, true, (97353/1000000)⟩⟩, ⟨.polynomial 91, [26, 85, 101, 13, 35], ⟨16, true, (106341/500000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (106341/500000)⟩, ⟨268, true, (97353/1000000)⟩, ⟨589, true, (185069/1000000)⟩, ⟨569, true, (164619/1000000)⟩, ⟨259, true, (187531/1000000)⟩, ⟨59, true, (72099/500000)⟩, ⟨245, true, (213257/1000000)⟩, ⟨489, true, (3997/25000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 92, [27, 84, 102, 57, 36], ⟨67, true, (158213/1000000)⟩⟩, ⟨.polynomial 116, [53, 13, 36, 93, 49], ⟨136, true, (163481/1000000)⟩⟩, ⟨.polynomial 117, [30, 86, 104, 41, 56], ⟨468, true, (13553/125000)⟩⟩, ⟨.polynomial 118, [47, 99, 11, 68, 86], ⟨679, true, (6161/50000)⟩⟩, ⟨.polynomial 17, [12, 23, 105, 100, 87], ⟨789, true, (9583/40000)⟩⟩, ⟨.polynomial 96, [47, 10, 69, 34, 23, 109, 87], ⟨479, true, (82421/500000)⟩⟩, ⟨.polynomial 119, [4, 110, 93, 36, 47, 15, 57], ⟨137, true, (14129/100000)⟩⟩, ⟨.polynomial 120, [42, 15, 94, 39, 41, 110, 56], ⟨127, true, (31469/200000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (31469/200000)⟩, ⟨137, true, (14129/100000)⟩, ⟨479, true, (82421/500000)⟩, ⟨789, true, (9583/40000)⟩, ⟨679, true, (6161/50000)⟩, ⟨468, true, (13553/125000)⟩, ⟨136, true, (163481/1000000)⟩, ⟨67, true, (158213/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨127, true, (31469/200000)⟩, ⟨137, true, (14129/100000)⟩, ⟨479, true, (82421/500000)⟩, ⟨789, true, (9583/40000)⟩, ⟨679, true, (6161/50000)⟩, ⟨468, true, (13553/125000)⟩, ⟨67, true, (158213/1000000)⟩, ⟨16, true, (106341/500000)⟩, ⟨268, true, (97353/1000000)⟩, ⟨589, true, (185069/1000000)⟩, ⟨569, true, (164619/1000000)⟩, ⟨259, true, (187531/1000000)⟩, ⟨59, true, (72099/500000)⟩, ⟨245, true, (213257/1000000)⟩, ⟨489, true, (3997/25000)⟩, ⟨79, true, (61961/500000)⟩, ⟨28, true, (9181/62500)⟩, ⟨189, true, (44577/100000)⟩, ⟨169, true, (170251/500000)⟩, ⟨158, true, (257969/500000)⟩, ⟨146, true, (338999/1000000)⟩, ⟨378, true, (293217/1000000)⟩, ⟨289, true, (493387/1000000)⟩, ⟨128, true, (521837/1000000)⟩, ⟨234, true, (305273/1000000)⟩, ⟨78, true, (12903/40000)⟩, ⟨18, true, (5641/15625)⟩, ⟨58, true, (89679/125000)⟩, ⟨45, true, (342059/1000000)⟩, ⟨27, false, (77261/250000)⟩, ⟨29, true, (387027/1000000)⟩, ⟨267, true, (18967/125000)⟩, ⟨126, true, (335837/1000000)⟩, ⟨469, true, (188691/1000000)⟩, ⟨579, true, (104399/1000000)⟩, ⟨456, true, (30557/200000)⟩, ⟨69, false, (72867/125000)⟩, ⟨179, true, (128831/1000000)⟩, ⟨567, true, (2867/15625)⟩, ⟨127, false, (4079/12500)⟩, ⟨17, false, (339663/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨26, true, (148629/1000000)⟩, ⟨25, true, (416603/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (164508751151461/251000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 27, 28, 31, 32, 33, 34, 37, 39, 40, 42, 43, 45, 46, 55, 57, 61, 65, 66, 67, 68, 70, 71, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 110, 111, 112, 113, 114] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 25, [28, 8, 64, 42, 27, 69, 54], ⟨256, true, (151189/1000000)⟩⟩, ⟨.polynomial 27, [75, 23, 26, 12, 28, 69, 57], ⟨578, true, (329957/1000000)⟩⟩, ⟨.polynomial 31, [45, 7, 29, 71, 18, 37, 51], ⟨46, true, (162721/1000000)⟩⟩, ⟨.polynomial 101, [29, 37, 20, 77, 76, 1, 55], ⟨157, true, (125309/1000000)⟩⟩, ⟨.polynomial 32, [72, 30, 19, 27, 34, 62, 49], ⟨27, true, (12159/62500)⟩⟩, ⟨.polynomial 102, [39, 28, 73, 24, 16, 63, 50], ⟨257, true, (17377/100000)⟩⟩, ⟨.polynomial 35, [49, 63, 0, 78, 80, 14, 35], ⟨568, true, (51739/250000)⟩⟩, ⟨.polynomial 36, [75, 79, 22, 15, 37, 64, 36], ⟨689, true, (18349/100000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (18349/100000)⟩, ⟨568, true, (51739/250000)⟩, ⟨257, true, (17377/100000)⟩, ⟨27, true, (12159/62500)⟩, ⟨157, true, (125309/1000000)⟩, ⟨46, true, (162721/1000000)⟩, ⟨578, true, (329957/1000000)⟩, ⟨256, true, (151189/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [32, 26, 78, 73, 49, 41, 55], ⟨269, true, (240471/1000000)⟩⟩, ⟨.polynomial 38, [33, 46, 76, 77, 50, 11, 60], ⟨379, true, (87649/500000)⟩⟩, ⟨.polynomial 39, [5, 84, 4], ⟨25, true, (230657/500000)⟩⟩, ⟨.polynomial 40, [6, 67, 79], ⟨79, false, (118533/500000)⟩⟩, ⟨.polynomial 40, [7, 27, 80], ⟨29, true, (205733/500000)⟩⟩, ⟨.polynomial 105, [10, 85, 18], ⟨48, true, (72829/200000)⟩⟩, ⟨.polynomial 43, [89, 29, 16], ⟨49, true, (95441/250000)⟩⟩, ⟨.polynomial 121, [89, 21, 53], ⟨56, true, (434701/1000000)⟩⟩]
def state34 : List Endpoint := [⟨56, true, (434701/1000000)⟩, ⟨49, true, (95441/250000)⟩, ⟨48, true, (72829/200000)⟩, ⟨29, true, (205733/500000)⟩, ⟨79, false, (118533/500000)⟩, ⟨25, true, (230657/500000)⟩, ⟨379, true, (87649/500000)⟩, ⟨269, true, (240471/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 122, [69, 88, 9], ⟨56, false, (576539/1000000)⟩⟩, ⟨.polynomial 44, [91, 70, 15], ⟨78, false, (226769/500000)⟩⟩, ⟨.polynomial 44, [92, 43, 16], ⟨58, true, (186383/250000)⟩⟩, ⟨.polynomial 45, [26, 91, 78], ⟨18, true, (199341/500000)⟩⟩, ⟨.polynomial 106, [60, 2, 78], ⟨18, false, (700201/1000000)⟩⟩, ⟨.polynomial 46, [27, 93, 78], ⟨78, true, (344213/1000000)⟩⟩, ⟨.polynomial 47, [28, 37, 26], ⟨69, true, (81071/200000)⟩⟩, ⟨.polynomial 123, [1, 38, 26], ⟨89, true, (70771/100000)⟩⟩]
def state35 : List Endpoint := [⟨89, true, (70771/100000)⟩, ⟨69, true, (81071/200000)⟩, ⟨78, true, (344213/1000000)⟩, ⟨18, false, (700201/1000000)⟩, ⟨18, true, (199341/500000)⟩, ⟨58, true, (186383/250000)⟩, ⟨78, false, (226769/500000)⟩, ⟨56, false, (576539/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 124, [93, 32, 29], ⟨248, true, (298777/1000000)⟩⟩, ⟨.polynomial 48, [24, 33, 18], ⟨258, true, (227749/500000)⟩⟩, ⟨.polynomial 125, [58, 34, 85], ⟨128, true, (52619/100000)⟩⟩, ⟨.polynomial 49, [27, 95, 64], ⟨129, true, (47397/125000)⟩⟩, ⟨.polynomial 50, [59, 36, 85], ⟨278, true, (342089/1000000)⟩⟩, ⟨.polynomial 51, [37, 20, 21], ⟨289, true, (260657/500000)⟩⟩, ⟨.polynomial 126, [90, 67, 34], ⟨169, true, (345051/1000000)⟩⟩, ⟨.polynomial 107, [18, 67], ⟨26, true, (177/1000)⟩⟩]
def state36 : List Endpoint := [⟨26, true, (177/1000)⟩, ⟨169, true, (345051/1000000)⟩, ⟨289, true, (260657/500000)⟩, ⟨278, true, (342089/1000000)⟩, ⟨129, true, (47397/125000)⟩, ⟨128, true, (52619/100000)⟩, ⟨258, true, (227749/500000)⟩, ⟨248, true, (298777/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨26, true, (177/1000)⟩, ⟨169, true, (345051/1000000)⟩, ⟨289, true, (260657/500000)⟩, ⟨278, true, (342089/1000000)⟩, ⟨129, true, (47397/125000)⟩, ⟨128, true, (52619/100000)⟩, ⟨258, true, (227749/500000)⟩, ⟨248, true, (298777/1000000)⟩, ⟨89, true, (70771/100000)⟩, ⟨69, true, (81071/200000)⟩, ⟨78, true, (344213/1000000)⟩, ⟨18, false, (700201/1000000)⟩, ⟨18, true, (199341/500000)⟩, ⟨58, true, (186383/250000)⟩, ⟨78, false, (226769/500000)⟩, ⟨56, false, (576539/1000000)⟩, ⟨56, true, (434701/1000000)⟩, ⟨49, true, (95441/250000)⟩, ⟨48, true, (72829/200000)⟩, ⟨29, true, (205733/500000)⟩, ⟨79, false, (118533/500000)⟩, ⟨25, true, (230657/500000)⟩, ⟨379, true, (87649/500000)⟩, ⟨269, true, (240471/1000000)⟩, ⟨257, true, (17377/100000)⟩, ⟨27, true, (12159/62500)⟩, ⟨157, true, (125309/1000000)⟩, ⟨256, true, (151189/1000000)⟩, ⟨127, true, (31469/200000)⟩, ⟨137, true, (14129/100000)⟩, ⟨479, true, (82421/500000)⟩, ⟨67, true, (158213/1000000)⟩, ⟨16, true, (106341/500000)⟩, ⟨589, true, (185069/1000000)⟩, ⟨569, true, (164619/1000000)⟩, ⟨59, true, (72099/500000)⟩, ⟨245, true, (213257/1000000)⟩, ⟨489, true, (3997/25000)⟩, ⟨79, true, (61961/500000)⟩, ⟨28, true, (9181/62500)⟩, ⟨146, true, (338999/1000000)⟩, ⟨378, true, (293217/1000000)⟩, ⟨234, true, (305273/1000000)⟩, ⟨45, true, (342059/1000000)⟩, ⟨579, true, (104399/1000000)⟩, ⟨127, false, (4079/12500)⟩, ⟨123, true, (75493/250000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (164508751151461/251000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 31, 32, 33, 34, 38, 39, 41, 42, 44, 45, 46, 47, 48, 52, 53, 56, 60, 66, 71, 73, 76, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 108] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 58, [41, 14], ⟨38, true, (163221/1000000)⟩⟩, ⟨.polynomial 108, [47, 46], ⟨237, true, (205647/1000000)⟩⟩, ⟨.polynomial 60, [44], ⟨123, true, (305273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [59, 69, 41, 28, 46, 39, 65], ⟨457, true, (82779/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [60, 70, 42, 29, 22, 11, 41], ⟨478, true, (2289/10000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [61, 71, 43, 30, 21, 32, 39], ⟨567, true, (51607/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [62, 72, 44, 31, 19, 12, 39], ⟨578, true, (69661/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [63, 73, 45, 32, 16, 30], ⟨679, true, (64331/500000)⟩⟩]
def state37 : List Endpoint := [⟨679, true, (64331/500000)⟩, ⟨578, true, (69661/200000)⟩, ⟨567, true, (51607/250000)⟩, ⟨478, true, (2289/10000)⟩, ⟨457, true, (82779/500000)⟩, ⟨123, true, (305273/1000000)⟩, ⟨237, true, (205647/1000000)⟩, ⟨38, true, (163221/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [64, 74, 46, 33, 16, 10], ⟨789, true, (124301/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [24, 3, 40, 80, 79, 69, 10], ⟨179, true, (133657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [64, 3, 20, 81, 31, 49], ⟨27, true, (196751/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [65, 4, 21, 82, 65], ⟨57, false, (183977/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [66, 5, 22, 83, 66], ⟨78, false, (43519/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [67, 6, 23, 84, 48, 21], ⟨79, true, (3293/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [68, 7, 24, 85, 68], ⟨578, false, (219641/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 8,9, true⟩, [69, 8, 25, 86, 68, 48], ⟨789, false, (183301/500000)⟩⟩]
def state38 : List Endpoint := [⟨789, false, (183301/500000)⟩, ⟨578, false, (219641/500000)⟩, ⟨79, true, (3293/25000)⟩, ⟨78, false, (43519/100000)⟩, ⟨57, false, (183977/1000000)⟩, ⟨27, true, (196751/1000000)⟩, ⟨179, true, (133657/1000000)⟩, ⟨789, true, (124301/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [27, 74, 85, 48, 89, 13, 84], ⟨236, true, (121193/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [4, 74, 86, 48, 5, 71], ⟨56, false, (541197/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [5, 75, 87, 49, 38, 71], ⟨69, false, (276271/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [6, 76, 88, 50, 40, 43, 70], ⟨256, false, (168497/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,8, false⟩, [7, 77, 89, 51, 59, 23], ⟨268, true, (20899/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,8, false⟩, [8, 78, 90, 52, 20, 62], ⟨368, true, (4877/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 79, 91, 53, 65, 18, 85], ⟨456, true, (161729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [10, 80, 92, 54, 41, 18], ⟨468, true, (126733/1000000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (126733/1000000)⟩, ⟨456, true, (161729/1000000)⟩, ⟨368, true, (4877/50000)⟩, ⟨268, true, (20899/200000)⟩, ⟨256, false, (168497/500000)⟩, ⟨69, false, (276271/500000)⟩, ⟨56, false, (541197/1000000)⟩, ⟨236, true, (121193/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨468, true, (126733/1000000)⟩, ⟨456, true, (161729/1000000)⟩, ⟨368, true, (4877/50000)⟩, ⟨268, true, (20899/200000)⟩, ⟨256, false, (168497/500000)⟩, ⟨69, false, (276271/500000)⟩, ⟨56, false, (541197/1000000)⟩, ⟨236, true, (121193/1000000)⟩, ⟨789, false, (183301/500000)⟩, ⟨578, false, (219641/500000)⟩, ⟨79, true, (3293/25000)⟩, ⟨78, false, (43519/100000)⟩, ⟨27, true, (196751/1000000)⟩, ⟨179, true, (133657/1000000)⟩, ⟨789, true, (124301/500000)⟩, ⟨679, true, (64331/500000)⟩, ⟨578, true, (69661/200000)⟩, ⟨567, true, (51607/250000)⟩, ⟨457, true, (82779/500000)⟩, ⟨123, true, (305273/1000000)⟩, ⟨237, true, (205647/1000000)⟩, ⟨26, true, (177/1000)⟩, ⟨278, true, (342089/1000000)⟩, ⟨129, true, (47397/125000)⟩, ⟨128, true, (52619/100000)⟩, ⟨89, true, (70771/100000)⟩, ⟨78, true, (344213/1000000)⟩, ⟨18, true, (199341/500000)⟩, ⟨49, true, (95441/250000)⟩, ⟨29, true, (205733/500000)⟩, ⟨379, true, (87649/500000)⟩, ⟨269, true, (240471/1000000)⟩, ⟨257, true, (17377/100000)⟩, ⟨157, true, (125309/1000000)⟩, ⟨127, true, (31469/200000)⟩, ⟨137, true, (14129/100000)⟩, ⟨479, true, (82421/500000)⟩, ⟨67, true, (158213/1000000)⟩, ⟨59, true, (72099/500000)⟩, ⟨489, true, (3997/25000)⟩, ⟨146, true, (338999/1000000)⟩, ⟨579, true, (104399/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (164508751151461/251000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 27, 28, 29, 32, 34, 36, 41, 43, 46, 47, 48, 50, 52, 53, 54, 55, 59, 61, 64, 68, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [11, 51, 62, 37, 28, 36, 39], ⟨469, true, (52089/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [12, 52, 63, 38, 65, 10], ⟨567, false, (11583/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,9, false⟩, [13, 53, 64, 39, 12, 10], ⟨679, false, (22721/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [14, 54, 65, 40, 28, 17], ⟨689, true, (204363/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [50, 4, 7, 65, 33, 32, 29], ⟨69, true, (108349/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [50, 18, 65, 39, 66, 45, 4], ⟨467, true, (165929/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [49, 2, 64, 8, 25, 30, 29], ⟨126, true, (173809/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [50, 3, 65, 9, 27, 29, 67], ⟨267, true, (40867/250000)⟩⟩]
def state40 : List Endpoint := [⟨267, true, (40867/250000)⟩, ⟨126, true, (173809/500000)⟩, ⟨467, true, (165929/1000000)⟩, ⟨69, true, (108349/250000)⟩, ⟨689, true, (204363/1000000)⟩, ⟨679, false, (22721/125000)⟩, ⟨567, false, (11583/50000)⟩, ⟨469, true, (52089/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 62, [20, 72, 40], ⟨25, true, (463521/1000000)⟩⟩, ⟨.polynomial 0, [59, 19, 69], ⟨27, false, (29989/100000)⟩⟩, ⟨.polynomial 63, [75, 74, 28], ⟨45, true, (175779/500000)⟩⟩, ⟨.polynomial 111, [75, 48, 28], ⟨56, true, (457641/1000000)⟩⟩, ⟨.polynomial 111, [18, 76, 29], ⟨67, false, (241769/1000000)⟩⟩, ⟨.polynomial 127, [61, 1, 75], ⟨568, false, (162927/500000)⟩⟩, ⟨.polynomial 112, [78, 40, 30], ⟨58, true, (392759/500000)⟩⟩, ⟨.polynomial 128, [77, 10, 11], ⟨89, true, (730759/1000000)⟩⟩]
def state41 : List Endpoint := [⟨89, true, (730759/1000000)⟩, ⟨58, true, (392759/500000)⟩, ⟨568, false, (162927/500000)⟩, ⟨67, false, (241769/1000000)⟩, ⟨56, true, (457641/1000000)⟩, ⟨45, true, (175779/500000)⟩, ⟨27, false, (29989/100000)⟩, ⟨25, true, (463521/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 66, [23, 77, 75], ⟨234, true, (307193/1000000)⟩⟩, ⟨.polynomial 70, [9, 20, 68], ⟨278, true, (360963/1000000)⟩⟩, ⟨.polynomial 72, [77, 76, 17], ⟨349, true, (98589/250000)⟩⟩, ⟨.polynomial 73, [54, 49, 32], ⟨139, true, (90049/200000)⟩⟩, ⟨.polynomial 75, [75, 14, 73], ⟨146, true, (351929/1000000)⟩⟩, ⟨.polynomial 77, [54, 38, 74], ⟨156, true, (424737/1000000)⟩⟩, ⟨.polynomial 79, [75, 35, 37], ⟨169, true, (355319/1000000)⟩⟩, ⟨.polynomial 81, [8, 86, 61, 50, 70], ⟨15, true, (18617/125000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (18617/125000)⟩, ⟨169, true, (355319/1000000)⟩, ⟨156, true, (424737/1000000)⟩, ⟨146, true, (351929/1000000)⟩, ⟨139, true, (90049/200000)⟩, ⟨349, true, (98589/250000)⟩, ⟨278, true, (360963/1000000)⟩, ⟨234, true, (307193/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨15, true, (18617/125000)⟩, ⟨169, true, (355319/1000000)⟩, ⟨156, true, (424737/1000000)⟩, ⟨146, true, (351929/1000000)⟩, ⟨139, true, (90049/200000)⟩, ⟨349, true, (98589/250000)⟩, ⟨278, true, (360963/1000000)⟩, ⟨234, true, (307193/1000000)⟩, ⟨89, true, (730759/1000000)⟩, ⟨58, true, (392759/500000)⟩, ⟨568, false, (162927/500000)⟩, ⟨67, false, (241769/1000000)⟩, ⟨56, true, (457641/1000000)⟩, ⟨45, true, (175779/500000)⟩, ⟨27, false, (29989/100000)⟩, ⟨25, true, (463521/1000000)⟩, ⟨267, true, (40867/250000)⟩, ⟨126, true, (173809/500000)⟩, ⟨69, true, (108349/250000)⟩, ⟨679, false, (22721/125000)⟩, ⟨567, false, (11583/50000)⟩, ⟨456, true, (161729/1000000)⟩, ⟨256, false, (168497/500000)⟩, ⟨69, false, (276271/500000)⟩, ⟨578, false, (219641/500000)⟩, ⟨567, true, (51607/250000)⟩, ⟨123, true, (305273/1000000)⟩, ⟨26, true, (177/1000)⟩, ⟨78, true, (344213/1000000)⟩, ⟨269, true, (240471/1000000)⟩, ⟨59, true, (72099/500000)⟩, ⟨579, true, (104399/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 25, 28, 29, 33, 41, 43, 45, 50, 55, 62, 65, 66, 68, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 4, [48, 8, 30, 28, 34], ⟨79, true, (26833/200000)⟩⟩, ⟨.polynomial 83, [8, 5, 27, 6, 34], ⟨239, true, (295151/1000000)⟩⟩, ⟨.polynomial 86, [15, 42, 2, 43, 34], ⟨59, true, (15211/100000)⟩⟩, ⟨.polynomial 88, [24, 43, 44, 5, 35], ⟨569, true, (178239/1000000)⟩⟩, ⟨.polynomial 115, [31, 41, 50, 20, 15], ⟨268, true, (65483/500000)⟩⟩, ⟨.polynomial 91, [17, 43, 51, 7, 15], ⟨16, true, (125917/500000)⟩⟩, ⟨.polynomial 92, [18, 43, 52, 31, 16], ⟨67, true, (189527/1000000)⟩⟩, ⟨.polynomial 93, [35, 51, 6, 13, 21], ⟨789, true, (268233/1000000)⟩⟩]
def state43 : List Endpoint := [⟨789, true, (268233/1000000)⟩, ⟨67, true, (189527/1000000)⟩, ⟨16, true, (125917/500000)⟩, ⟨268, true, (65483/500000)⟩, ⟨569, true, (178239/1000000)⟩, ⟨59, true, (15211/100000)⟩, ⟨239, true, (295151/1000000)⟩, ⟨79, true, (26833/200000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 129, [56, 0, 36, 39, 32], ⟨79, true, (4331/31250)⟩⟩, ⟨.polynomial 130, [25, 40, 53, 34, 28], ⟨257, true, (39901/200000)⟩⟩, ⟨.polynomial 131, [39, 41, 54, 6, 29], ⟨259, true, (229309/1000000)⟩⟩, ⟨.polynomial 132, [18, 8, 16, 26, 9, 24, 46], ⟨249, true, (95061/250000)⟩⟩, ⟨.polynomial 133, [28, 9, 56, 24, 41, 60, 31], ⟨25, true, (246989/500000)⟩⟩, ⟨.polynomial 25, [26, 8, 55, 40, 22, 58, 35], ⟨48, true, (402251/1000000)⟩⟩, ⟨.polynomial 26, [27, 58, 62, 2, 63, 3, 50], ⟨457, true, (8519/50000)⟩⟩, ⟨.polynomial 134, [27, 59, 8, 4, 63, 44, 51], ⟨567, true, (1033/5000)⟩⟩]
def state44 : List Endpoint := [⟨567, true, (1033/5000)⟩, ⟨457, true, (8519/50000)⟩, ⟨48, true, (402251/1000000)⟩, ⟨25, true, (246989/500000)⟩, ⟨249, true, (95061/250000)⟩, ⟨259, true, (229309/1000000)⟩, ⟨257, true, (39901/200000)⟩, ⟨79, true, (4331/31250)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 134, [28, 60, 9, 5, 64, 45, 36], ⟨29, true, (23393/50000)⟩⟩, ⟨.polynomial 134, [37, 53, 29, 61, 65, 46, 10], ⟨259, false, (149337/500000)⟩⟩, ⟨.polynomial 135, [12, 49, 19, 66, 65, 2, 41], ⟨157, true, (1777/12500)⟩⟩, ⟨.polynomial 136, [22, 9, 36, 4, 64, 0, 39], ⟨124, true, (307907/500000)⟩⟩, ⟨.polynomial 137, [64, 14, 11, 37, 3, 59, 34], ⟨169, true, (95959/250000)⟩⟩, ⟨.polynomial 35, [8, 58, 11, 67, 69, 16, 31], ⟨27, true, (2353/10000)⟩⟩, ⟨.polynomial 36, [66, 68, 13, 17, 5, 59, 36], ⟨689, true, (46891/200000)⟩⟩, ⟨.polynomial 138, [71, 0, 54, 69, 20, 60, 33], ⟨79, true, (140123/1000000)⟩⟩]
def state45 : List Endpoint := [⟨79, true, (140123/1000000)⟩, ⟨689, true, (46891/200000)⟩, ⟨27, true, (2353/10000)⟩, ⟨169, true, (95959/250000)⟩, ⟨124, true, (307907/500000)⟩, ⟨157, true, (1777/12500)⟩, ⟨259, false, (149337/500000)⟩, ⟨29, true, (23393/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨79, true, (140123/1000000)⟩, ⟨689, true, (46891/200000)⟩, ⟨27, true, (2353/10000)⟩, ⟨169, true, (95959/250000)⟩, ⟨124, true, (307907/500000)⟩, ⟨259, false, (149337/500000)⟩, ⟨567, true, (1033/5000)⟩, ⟨48, true, (402251/1000000)⟩, ⟨67, true, (189527/1000000)⟩, ⟨569, true, (178239/1000000)⟩, ⟨234, true, (307193/1000000)⟩, ⟨45, true, (175779/500000)⟩, ⟨69, true, (108349/250000)⟩, ⟨567, false, (11583/50000)⟩, ⟨123, true, (305273/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨29, false, (1154140805683/2200000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 6, 8, 10, 17, 20, 31, 37, 42, 44, 50, 57, 58, 60, 66, 67, 68, 72] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 139, [11, 1, 18, 12, 7, 9, 16], ⟨469, true, (221823/1000000)⟩⟩, ⟨.polynomial 37, [11, 4, 5, 20, 15, 0, 16], ⟨269, true, (2217/8000)⟩⟩, ⟨.polynomial 121, [23, 10, 8], ⟨56, true, (489127/1000000)⟩⟩, ⟨.polynomial 140, [1, 8], ⟨256, true, (39243/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [21, 24, 4, 6, 1, 0, 13], ⟨567, true, (29769/125000)⟩⟩]
def state46 : List Endpoint := [⟨567, true, (29769/125000)⟩, ⟨256, true, (39243/200000)⟩, ⟨56, true, (489127/1000000)⟩, ⟨269, true, (2217/8000)⟩, ⟨469, true, (221823/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  exact false_of_endpoints (index := areaIndex (5,6,7))
    (l := 0) (u := 18) (low := (29769/125000)) (high := (11583/50000))
    hstate46 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRppmmmpmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmmpm
