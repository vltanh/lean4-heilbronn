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

/-! The scalar contradiction of the CR/SH route BoundsRppmmmpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpmmpp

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true] ++ base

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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨156, false, (43391330893/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (464017/1000000)⟩, ⟨358, false, (464017/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10482555683/12600200000)⟩, ⟨24, false, (34407071844203/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (80036738848539/251000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,6) true (43391330893/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((43391330893/63001000000))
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
    cap_seed hs (2,5,8) false (52010516277/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52010516277/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,9) true (52010516277/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52010516277/63001000000))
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
    cap_seed hs (0,2,4) true (34407071844203/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((34407071844203/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (80036738848539/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-80036738848539/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 3 0 7 8 9
def clause : Clause := [[(-1,[78, 239]), (-1,[789, 23]), (1,[89, 237]), (-1,[79, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (1,[58, 247]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 1 7 0 2 8 9
def clause : Clause := [[(-1,[28, 179]), (-1,[289, 17]), (1,[89, 127]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(-1,[258, 379]), (-1,[589, 237]), (1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 77, 70], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [89, 77, 87, 82, 23], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [84, 72, 83, 79, 18], ⟨37, true, (90239/500000)⟩⟩, ⟨.polynomial 3, [80, 72, 78, 73, 19], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [92, 69, 89, 72, 28], ⟨123, true, (55291/500000)⟩⟩, ⟨.polynomial 5, [81, 45, 80, 46, 24], ⟨589, true, (111671/1000000)⟩⟩, ⟨.polynomial 6, [62, 39, 57, 46, 9], ⟨359, true, (132177/1000000)⟩⟩, ⟨.polynomial 7, [72, 35, 68, 45, 9], ⟨127, true, (6291/62500)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (6291/62500)⟩, ⟨359, true, (132177/1000000)⟩, ⟨589, true, (111671/1000000)⟩, ⟨123, true, (55291/500000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (90239/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨578, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 36, 58, 46, 10], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [86, 68, 79, 72, 8], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 10, [86, 40, 81, 44, 25], ⟨568, true, (125097/1000000)⟩⟩, ⟨.polynomial 11, [84, 5, 80, 44, 11], ⟨59, true, (10859/100000)⟩⟩, ⟨.polynomial 12, [58, 0, 56, 89, 57, 88, 34], ⟨789, true, (27561/200000)⟩⟩, ⟨.polynomial 13, [83, 79, 0, 101, 9, 80, 26], ⟨237, true, (22877/200000)⟩⟩, ⟨.polynomial 14, [44, 101, 85, 79, 88, 78, 25], ⟨16, true, (69711/500000)⟩⟩, ⟨.polynomial 15, [95, 74, 56, 5, 93, 78, 31], ⟨247, true, (64663/500000)⟩⟩]
def state1 : List Endpoint := [⟨247, true, (64663/500000)⟩, ⟨16, true, (69711/500000)⟩, ⟨237, true, (22877/200000)⟩, ⟨789, true, (27561/200000)⟩, ⟨59, true, (10859/100000)⟩, ⟨568, true, (125097/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [93, 60, 86, 9, 92, 61, 36], ⟨578, true, (151747/1000000)⟩⟩, ⟨.polynomial 17, [103, 53, 93, 81, 15, 59, 26], ⟨46, true, (3031/25000)⟩⟩, ⟨.polynomial 18, [94, 43, 12, 90, 6, 44, 31], ⟨567, true, (97007/1000000)⟩⟩, ⟨.polynomial 19, [87, 50, 84, 68, 14, 56, 25], ⟨267, true, (49103/500000)⟩⟩, ⟨.polynomial 20, [76, 47, 63, 65, 75, 52, 25], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 21, [11, 98, 84], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 22, [44, 19, 99], ⟨357, false, (603017/1000000)⟩⟩, ⟨.polynomial 23, [5, 94, 59], ⟨48, true, (7681/25000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (7681/25000)⟩, ⟨357, false, (603017/1000000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨479, true, (19969/200000)⟩, ⟨267, true, (49103/500000)⟩, ⟨567, true, (97007/1000000)⟩, ⟨46, true, (3031/25000)⟩, ⟨578, true, (151747/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [40, 95, 13], ⟨56, false, (329199/500000)⟩⟩, ⟨.polynomial 25, [102, 41, 8], ⟨78, false, (157937/250000)⟩⟩, ⟨.polynomial 26, [11, 97, 56], ⟨18, true, (162711/500000)⟩⟩, ⟨.polynomial 27, [13, 85, 72], ⟨239, true, (60077/200000)⟩⟩, ⟨.polynomial 28, [8, 88, 54], ⟨278, true, (142103/500000)⟩⟩, ⟨.polynomial 29, [9, 87, 54], ⟨269, true, (142103/500000)⟩⟩, ⟨.polynomial 30, [65, 13, 58], ⟨158, true, (337747/1000000)⟩⟩, ⟨.polynomial 31, [77, 5], ⟨38, true, (21341/200000)⟩⟩]
def state3 : List Endpoint := [⟨38, true, (21341/200000)⟩, ⟨158, true, (337747/1000000)⟩, ⟨269, true, (142103/500000)⟩, ⟨278, true, (142103/500000)⟩, ⟨239, true, (60077/200000)⟩, ⟨18, true, (162711/500000)⟩, ⟨78, false, (157937/250000)⟩, ⟨56, false, (329199/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [78, 9], ⟨358, true, (5727/50000)⟩⟩, ⟨.polynomial 33, [101], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 34, [89], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [55, 80, 31, 32, 111, 2, 29], ⟨578, true, (176547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [54, 72, 107, 18, 124, 104, 103], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [54, 16, 33, 116, 121, 101, 7], ⟨267, true, (114539/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [13, 19, 110, 115, 111, 71, 67], ⟨179, true, (14909/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [55, 3, 109, 116, 17, 37], ⟨27, true, (102903/1000000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (102903/1000000)⟩, ⟨179, true, (14909/125000)⟩, ⟨267, true, (114539/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨578, true, (176547/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (5727/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨27, true, (102903/1000000)⟩, ⟨179, true, (14909/125000)⟩, ⟨267, true, (114539/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨578, true, (176547/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (5727/50000)⟩, ⟨38, true, (21341/200000)⟩, ⟨158, true, (337747/1000000)⟩, ⟨269, true, (142103/500000)⟩, ⟨278, true, (142103/500000)⟩, ⟨239, true, (60077/200000)⟩, ⟨18, true, (162711/500000)⟩, ⟨48, true, (7681/25000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨247, true, (64663/500000)⟩, ⟨16, true, (69711/500000)⟩, ⟨789, true, (27561/200000)⟩, ⟨59, true, (10859/100000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (6291/62500)⟩, ⟨589, true, (111671/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨156, false, (43391330893/63001000000)⟩, ⟨358, false, (464017/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10482555683/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 24, 25, 27, 28, 31, 32, 34, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 61, 62, 63, 65, 66, 68, 70, 71, 73, 75, 76, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 92, 93, 94, 95, 97, 98, 100, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 116, 117, 119, 120, 122, 123, 125, 127, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [37, 4, 74, 79, 37], ⟨78, false, (151737/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [38, 5, 75, 80, 20, 74], ⟨79, true, (54101/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [39, 6, 76, 81, 44, 30, 63], ⟨347, false, (616683/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [40, 7, 77, 82, 44, 10], ⟨357, false, (492341/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [40, 50, 79, 21, 81, 38], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [41, 51, 80, 22, 86, 60, 59], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [42, 52, 81, 23, 84, 15], ⟨568, true, (31857/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,9, false⟩, [43, 53, 82, 24, 42, 30], ⟨169, false, (573089/1000000)⟩⟩]
def state5 : List Endpoint := [⟨169, false, (573089/1000000)⟩, ⟨568, true, (31857/250000)⟩, ⟨456, true, (5987/50000)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (492341/1000000)⟩, ⟨347, false, (616683/1000000)⟩, ⟨79, true, (54101/500000)⟩, ⟨78, false, (151737/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 51, 6, 84, 89, 2, 61], ⟨457, true, (24827/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [4, 52, 7, 85, 87, 2, 31], ⟨578, true, (19781/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 54, 85, 86, 91, 1, 64], ⟨456, true, (12627/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [10, 55, 86, 87, 84, 29], ⟨689, true, (127453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [45, 63, 33, 28, 80, 65, 60], ⟨579, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [45, 63, 80, 83, 13, 93, 87], ⟨67, true, (30151/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [46, 64, 81, 84, 83, 5, 4], ⟨567, true, (28039/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [46, 64, 36, 84, 85, 4, 67], ⟨467, true, (58993/500000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (58993/500000)⟩, ⟨567, true, (28039/250000)⟩, ⟨67, true, (30151/250000)⟩, ⟨579, true, (22547/200000)⟩, ⟨689, true, (127453/1000000)⟩, ⟨456, true, (12627/100000)⟩, ⟨578, true, (19781/100000)⟩, ⟨457, true, (24827/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [45, 4, 26, 83, 100, 29, 93], ⟨16, true, (168363/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [46, 35, 83, 28, 101, 30, 94], ⟨17, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [45, 69, 38, 80, 104, 103, 102], ⟨27, true, (104167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [16, 3, 79, 82, 105, 104, 0], ⟨26, true, (106967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 4, 80, 83, 84, 40], ⟨136, true, (61391/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [45, 68, 6, 70, 36, 105, 1], ⟨27, true, (121333/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [14, 65, 23, 69, 28, 25, 34], ⟨237, true, (86177/500000)⟩⟩, ⟨.polynomial 35, [1, 102, 92], ⟨25, true, (307333/1000000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (307333/1000000)⟩, ⟨237, true, (86177/500000)⟩, ⟨27, true, (121333/1000000)⟩, ⟨136, true, (61391/500000)⟩, ⟨26, true, (106967/1000000)⟩, ⟨27, true, (104167/1000000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨16, true, (168363/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [104, 103, 15], ⟨45, true, (62027/200000)⟩⟩, ⟨.polynomial 0, [62, 104, 15], ⟨78, false, (117137/200000)⟩⟩, ⟨.polynomial 37, [9, 101, 72], ⟨18, true, (354363/1000000)⟩⟩, ⟨.polynomial 38, [13, 102, 71], ⟨78, true, (76651/250000)⟩⟩, ⟨.polynomial 39, [31, 98, 91], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 40, [6, 95, 85], ⟨239, true, (179177/500000)⟩⟩, ⟨.polynomial 41, [99, 96, 17], ⟨259, true, (59747/200000)⟩⟩, ⟨.polynomial 42, [33, 98, 75], ⟨278, true, (300539/1000000)⟩⟩]
def state8 : List Endpoint := [⟨278, true, (300539/1000000)⟩, ⟨259, true, (59747/200000)⟩, ⟨239, true, (179177/500000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (76651/250000)⟩, ⟨18, true, (354363/1000000)⟩, ⟨78, false, (117137/200000)⟩, ⟨45, true, (62027/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨278, true, (300539/1000000)⟩, ⟨259, true, (59747/200000)⟩, ⟨239, true, (179177/500000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (76651/250000)⟩, ⟨18, true, (354363/1000000)⟩, ⟨78, false, (117137/200000)⟩, ⟨45, true, (62027/200000)⟩, ⟨25, true, (307333/1000000)⟩, ⟨27, true, (121333/1000000)⟩, ⟨136, true, (61391/500000)⟩, ⟨26, true, (106967/1000000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨467, true, (58993/500000)⟩, ⟨567, true, (28039/250000)⟩, ⟨67, true, (30151/250000)⟩, ⟨579, true, (22547/200000)⟩, ⟨689, true, (127453/1000000)⟩, ⟨456, true, (12627/100000)⟩, ⟨578, true, (19781/100000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (492341/1000000)⟩, ⟨179, true, (14909/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (21341/200000)⟩, ⟨48, true, (7681/25000)⟩, ⟨789, true, (27561/200000)⟩, ⟨59, true, (10859/100000)⟩, ⟨156, false, (43391330893/63001000000)⟩, ⟨358, false, (464017/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10482555683/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 33, 37, 38, 40, 46, 50, 51, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [10, 61, 50], ⟨138, true, (154391/500000)⟩⟩, ⟨.polynomial 44, [62, 61, 18], ⟨389, true, (313453/1000000)⟩⟩, ⟨.polynomial 45, [57, 15, 53], ⟨146, true, (151993/500000)⟩⟩, ⟨.polynomial 46, [56, 22, 52], ⟨158, true, (38381/100000)⟩⟩, ⟨.polynomial 47, [55, 27, 51], ⟨169, true, (38159/125000)⟩⟩, ⟨.polynomial 48, [54, 28, 33], ⟨189, true, (350077/1000000)⟩⟩, ⟨.polynomial 1, [89, 82, 14, 32, 51], ⟨28, true, (111051/1000000)⟩⟩, ⟨.polynomial 2, [86, 11, 33, 84, 48], ⟨37, true, (49703/250000)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (49703/250000)⟩, ⟨28, true, (111051/1000000)⟩, ⟨189, true, (350077/1000000)⟩, ⟨169, true, (38159/125000)⟩, ⟨158, true, (38381/100000)⟩, ⟨146, true, (151993/500000)⟩, ⟨389, true, (313453/1000000)⟩, ⟨138, true, (154391/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [84, 83, 37, 13, 48], ⟨15, true, (117539/1000000)⟩⟩, ⟨.polynomial 3, [86, 82, 38, 13, 50], ⟨79, true, (55811/500000)⟩⟩, ⟨.polynomial 50, [17, 62, 1, 66, 34], ⟨59, true, (129979/1000000)⟩⟩, ⟨.polynomial 51, [68, 63, 67, 7, 35], ⟨589, true, (9057/62500)⟩⟩, ⟨.polynomial 52, [88, 60, 86, 31, 18], ⟨568, true, (141609/1000000)⟩⟩, ⟨.polynomial 53, [62, 92, 72, 4, 12, 90, 54], ⟨137, true, (127047/1000000)⟩⟩, ⟨.polynomial 12, [73, 3, 12, 91, 72, 90, 59], ⟨789, true, (148269/1000000)⟩⟩, ⟨.polynomial 54, [22, 83, 72, 26, 91, 85, 57], ⟨256, true, (137229/1000000)⟩⟩]
def state10 : List Endpoint := [⟨256, true, (137229/1000000)⟩, ⟨789, true, (148269/1000000)⟩, ⟨137, true, (127047/1000000)⟩, ⟨568, true, (141609/1000000)⟩, ⟨589, true, (9057/62500)⟩, ⟨59, true, (129979/1000000)⟩, ⟨79, true, (55811/500000)⟩, ⟨15, true, (117539/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [23, 16, 73, 25, 43, 85, 57], ⟨247, true, (30363/200000)⟩⟩, ⟨.polynomial 17, [25, 71, 93, 87, 10, 35, 53], ⟨46, true, (129787/1000000)⟩⟩, ⟨.polynomial 55, [23, 34, 12, 95, 93, 37, 58], ⟨157, true, (103711/1000000)⟩⟩, ⟨.polynomial 56, [12, 42, 85, 31, 99, 68, 59], ⟨127, true, (118987/1000000)⟩⟩, ⟨.polynomial 19, [23, 71, 91, 82, 45, 33, 53], ⟨267, true, (126467/1000000)⟩⟩, ⟨.polynomial 23, [3, 95, 75], ⟨48, true, (315787/1000000)⟩⟩, ⟨.polynomial 24, [63, 96, 9], ⟨56, false, (320943/500000)⟩⟩, ⟨.polynomial 25, [100, 64, 27], ⟨578, false, (476891/1000000)⟩⟩]
def state11 : List Endpoint := [⟨578, false, (476891/1000000)⟩, ⟨56, false, (320943/500000)⟩, ⟨48, true, (315787/1000000)⟩, ⟨267, true, (126467/1000000)⟩, ⟨127, true, (118987/1000000)⟩, ⟨157, true, (103711/1000000)⟩, ⟨46, true, (129787/1000000)⟩, ⟨247, true, (30363/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [39, 14, 71], ⟨69, true, (162613/500000)⟩⟩, ⟨.polynomial 28, [4, 93, 73], ⟨278, true, (312467/1000000)⟩⟩, ⟨.polynomial 29, [5, 93, 73], ⟨269, true, (312467/1000000)⟩⟩, ⟨.polynomial 31, [86, 33], ⟨38, true, (119267/1000000)⟩⟩, ⟨.polynomial 32, [87, 50], ⟨358, true, (5789/40000)⟩⟩, ⟨.polynomial 33, [32], ⟨123, true, (75493/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [73, 88, 20, 22, 106, 1, 18], ⟨578, true, (20563/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [8, 45, 46, 108, 106, 83, 26], ⟨179, true, (24751/200000)⟩⟩]
def state12 : List Endpoint := [⟨179, true, (24751/200000)⟩, ⟨578, true, (20563/100000)⟩, ⟨123, true, (75493/250000)⟩, ⟨358, true, (5789/40000)⟩, ⟨38, true, (119267/1000000)⟩, ⟨269, true, (312467/1000000)⟩, ⟨278, true, (312467/1000000)⟩, ⟨69, true, (162613/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨179, true, (24751/200000)⟩, ⟨578, true, (20563/100000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (119267/1000000)⟩, ⟨269, true, (312467/1000000)⟩, ⟨278, true, (312467/1000000)⟩, ⟨69, true, (162613/500000)⟩, ⟨578, false, (476891/1000000)⟩, ⟨48, true, (315787/1000000)⟩, ⟨127, true, (118987/1000000)⟩, ⟨157, true, (103711/1000000)⟩, ⟨247, true, (30363/200000)⟩, ⟨256, true, (137229/1000000)⟩, ⟨789, true, (148269/1000000)⟩, ⟨137, true, (127047/1000000)⟩, ⟨568, true, (141609/1000000)⟩, ⟨589, true, (9057/62500)⟩, ⟨59, true, (129979/1000000)⟩, ⟨146, true, (151993/500000)⟩, ⟨259, true, (59747/200000)⟩, ⟨239, true, (179177/500000)⟩, ⟨78, true, (76651/250000)⟩, ⟨18, true, (354363/1000000)⟩, ⟨45, true, (62027/200000)⟩, ⟨25, true, (307333/1000000)⟩, ⟨27, true, (121333/1000000)⟩, ⟨67, true, (30151/250000)⟩, ⟨456, true, (12627/100000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (43391330893/63001000000)⟩, ⟨358, false, (464017/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10482555683/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 29, 33, 34, 36, 37, 39, 40, 41, 47, 50, 52, 53, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [42, 1, 21, 75, 42], ⟨78, false, (115573/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [43, 2, 22, 76, 18, 72], ⟨79, true, (1861/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [44, 3, 23, 77, 47, 37, 63], ⟨347, false, (75637/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [45, 4, 24, 78, 46, 35], ⟨378, false, (85567/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [33, 50, 2, 30, 27, 31, 58], ⟨457, true, (130249/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [34, 51, 3, 31, 79, 20, 21], ⟨578, true, (692/3125)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 53, 78, 32, 29, 1, 61], ⟨456, true, (133939/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [6, 54, 79, 33, 81, 1], ⟨568, true, (2302/15625)⟩⟩]
def state13 : List Endpoint := [⟨568, true, (2302/15625)⟩, ⟨456, true, (133939/1000000)⟩, ⟨578, true, (692/3125)⟩, ⟨457, true, (130249/1000000)⟩, ⟨378, false, (85567/200000)⟩, ⟨347, false, (75637/125000)⟩, ⟨79, true, (1861/15625)⟩, ⟨78, false, (115573/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [7, 55, 80, 34, 79, 21], ⟨689, true, (2118/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [50, 0, 15, 81, 89, 79, 29], ⟨236, true, (24231/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 63, 19, 21, 29, 64, 61], ⟨579, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 63, 77, 79, 36, 87, 32], ⟨67, true, (127091/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [51, 64, 78, 80, 79, 7, 6], ⟨567, true, (116347/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [51, 23, 22, 80, 81, 6, 31], ⟨467, true, (1533/12500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [50, 5, 18, 80, 92, 36, 87], ⟨16, true, (93087/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [12, 1, 75, 77, 95, 94, 40], ⟨26, true, (6867/62500)⟩⟩]
def state14 : List Endpoint := [⟨26, true, (6867/62500)⟩, ⟨16, true, (93087/500000)⟩, ⟨467, true, (1533/12500)⟩, ⟨567, true, (116347/1000000)⟩, ⟨67, true, (127091/1000000)⟩, ⟨579, true, (114829/1000000)⟩, ⟨236, true, (24231/200000)⟩, ⟨689, true, (2118/15625)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [13, 2, 76, 78, 79, 30], ⟨136, true, (12619/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 64, 76, 77, 49, 24], ⟨568, false, (37043/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [49, 68, 5, 28, 42, 96, 2], ⟨27, true, (124481/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [47, 65, 19, 69, 21, 9, 39], ⟨237, true, (188989/1000000)⟩⟩, ⟨.polynomial 35, [1, 95, 87], ⟨25, true, (310481/1000000)⟩⟩, ⟨.polynomial 36, [97, 96, 16], ⟨45, true, (316249/1000000)⟩⟩, ⟨.polynomial 0, [64, 97, 16], ⟨78, false, (112411/200000)⟩⟩, ⟨.polynomial 37, [8, 95, 72], ⟨18, true, (186087/500000)⟩⟩]
def state15 : List Endpoint := [⟨18, true, (186087/500000)⟩, ⟨78, false, (112411/200000)⟩, ⟨45, true, (316249/1000000)⟩, ⟨25, true, (310481/1000000)⟩, ⟨237, true, (188989/1000000)⟩, ⟨27, true, (124481/1000000)⟩, ⟨568, false, (37043/100000)⟩, ⟨136, true, (12619/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨18, true, (186087/500000)⟩, ⟨78, false, (112411/200000)⟩, ⟨45, true, (316249/1000000)⟩, ⟨25, true, (310481/1000000)⟩, ⟨237, true, (188989/1000000)⟩, ⟨27, true, (124481/1000000)⟩, ⟨568, false, (37043/100000)⟩, ⟨136, true, (12619/100000)⟩, ⟨467, true, (1533/12500)⟩, ⟨567, true, (116347/1000000)⟩, ⟨67, true, (127091/1000000)⟩, ⟨579, true, (114829/1000000)⟩, ⟨236, true, (24231/200000)⟩, ⟨689, true, (2118/15625)⟩, ⟨568, true, (2302/15625)⟩, ⟨456, true, (133939/1000000)⟩, ⟨578, true, (692/3125)⟩, ⟨179, true, (24751/200000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (119267/1000000)⟩, ⟨278, true, (312467/1000000)⟩, ⟨48, true, (315787/1000000)⟩, ⟨157, true, (103711/1000000)⟩, ⟨256, true, (137229/1000000)⟩, ⟨789, true, (148269/1000000)⟩, ⟨59, true, (129979/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464017/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 26, 27, 29, 32, 34, 36, 37, 41, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [10, 64, 40], ⟨78, true, (313091/1000000)⟩⟩, ⟨.polynomial 39, [13, 61, 55], ⟨234, true, (61431/200000)⟩⟩, ⟨.polynomial 40, [6, 59, 51], ⟨239, true, (374989/1000000)⟩⟩, ⟨.polynomial 58, [26, 61, 17], ⟨258, true, (377557/1000000)⟩⟩, ⟨.polynomial 41, [63, 61, 15], ⟨259, true, (300829/1000000)⟩⟩, ⟨.polynomial 43, [12, 57, 47], ⟨138, true, (31219/100000)⟩⟩, ⟨.polynomial 44, [58, 57, 19], ⟨389, true, (20097/62500)⟩⟩, ⟨.polynomial 45, [53, 15, 50], ⟨146, true, (1929/6250)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (1929/6250)⟩, ⟨389, true, (20097/62500)⟩, ⟨138, true, (31219/100000)⟩, ⟨259, true, (300829/1000000)⟩, ⟨258, true, (377557/1000000)⟩, ⟨239, true, (374989/1000000)⟩, ⟨234, true, (61431/200000)⟩, ⟨78, true, (313091/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [30, 24, 49], ⟨158, true, (418151/1000000)⟩⟩, ⟨.polynomial 47, [52, 26, 48], ⟨169, true, (61951/200000)⟩⟩, ⟨.polynomial 48, [51, 27, 34], ⟨189, true, (11407/31250)⟩⟩, ⟨.polynomial 1, [82, 77, 14, 30, 49], ⟨28, true, (28971/250000)⟩⟩, ⟨.polynomial 49, [78, 77, 37, 12, 47], ⟨15, true, (128827/1000000)⟩⟩, ⟨.polynomial 3, [80, 76, 38, 12, 49], ⟨79, true, (60033/500000)⟩⟩, ⟨.polynomial 50, [16, 58, 1, 61, 40], ⟨59, true, (33817/250000)⟩⟩, ⟨.polynomial 51, [63, 59, 62, 6, 41], ⟨589, true, (155349/1000000)⟩⟩]
def state17 : List Endpoint := [⟨589, true, (155349/1000000)⟩, ⟨59, true, (33817/250000)⟩, ⟨79, true, (60033/500000)⟩, ⟨15, true, (128827/1000000)⟩, ⟨28, true, (28971/250000)⟩, ⟨189, true, (11407/31250)⟩, ⟨169, true, (61951/200000)⟩, ⟨158, true, (418151/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [82, 56, 80, 32, 17], ⟨568, true, (9467/62500)⟩⟩, ⟨.polynomial 59, [81, 41, 80, 57, 18], ⟨689, true, (27873/200000)⟩⟩, ⟨.polynomial 53, [59, 87, 68, 5, 12, 85, 54], ⟨137, true, (65501/500000)⟩⟩, ⟨.polynomial 12, [69, 4, 12, 86, 68, 85, 57], ⟨789, true, (37703/250000)⟩⟩, ⟨.polynomial 15, [22, 40, 68, 25, 41, 79, 56], ⟨247, true, (4983/31250)⟩⟩, ⟨.polynomial 60, [21, 78, 10, 26, 86, 41, 56], ⟨127, true, (31121/250000)⟩⟩, ⟨.polynomial 61, [18, 71, 6, 26, 17, 72, 52], ⟨357, true, (84657/500000)⟩⟩, ⟨.polynomial 17, [26, 68, 89, 83, 11, 38, 54], ⟨46, true, (65979/500000)⟩⟩]
def state18 : List Endpoint := [⟨46, true, (65979/500000)⟩, ⟨357, true, (84657/500000)⟩, ⟨127, true, (31121/250000)⟩, ⟨247, true, (4983/31250)⟩, ⟨789, true, (37703/250000)⟩, ⟨137, true, (65501/500000)⟩, ⟨689, true, (27873/200000)⟩, ⟨568, true, (9467/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 55, [24, 35, 13, 91, 89, 40, 59], ⟨157, true, (13873/125000)⟩⟩, ⟨.polynomial 19, [23, 68, 86, 78, 43, 33, 54], ⟨267, true, (131713/1000000)⟩⟩, ⟨.polynomial 62, [29, 66, 85, 90, 93, 84, 32], ⟨27, true, (62323/500000)⟩⟩, ⟨.polynomial 21, [0, 94, 86], ⟨25, true, (155323/500000)⟩⟩, ⟨.polynomial 23, [4, 92, 73], ⟨48, true, (158979/500000)⟩⟩, ⟨.polynomial 24, [65, 93, 12], ⟨56, false, (632023/1000000)⟩⟩, ⟨.polynomial 25, [97, 66, 29], ⟨578, false, (117601/250000)⟩⟩, ⟨.polynomial 57, [41, 17, 70], ⟨69, true, (340157/1000000)⟩⟩]
def state19 : List Endpoint := [⟨69, true, (340157/1000000)⟩, ⟨578, false, (117601/250000)⟩, ⟨56, false, (632023/1000000)⟩, ⟨48, true, (158979/500000)⟩, ⟨25, true, (155323/500000)⟩, ⟨27, true, (62323/500000)⟩, ⟨267, true, (131713/1000000)⟩, ⟨157, true, (13873/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 63, [96, 67, 14], ⟨69, false, (64413/100000)⟩⟩, ⟨.polynomial 28, [7, 91, 73], ⟨278, true, (317713/1000000)⟩⟩, ⟨.polynomial 29, [8, 91, 73], ⟨269, true, (317713/1000000)⟩⟩, ⟨.polynomial 31, [85, 36], ⟨38, true, (7857/62500)⟩⟩, ⟨.polynomial 33, [34], ⟨123, true, (61431/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 46, 47, 104, 102, 81, 27], ⟨179, true, (62447/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [74, 54, 37, 105, 23, 101], ⟨79, true, (24391/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [75, 55, 38, 106, 76, 66], ⟨378, false, (213829/500000)⟩⟩]
def state20 : List Endpoint := [⟨378, false, (213829/500000)⟩, ⟨79, true, (24391/200000)⟩, ⟨179, true, (62447/500000)⟩, ⟨123, true, (61431/200000)⟩, ⟨38, true, (7857/62500)⟩, ⟨269, true, (317713/1000000)⟩, ⟨278, true, (317713/1000000)⟩, ⟨69, false, (64413/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨378, false, (213829/500000)⟩, ⟨79, true, (24391/200000)⟩, ⟨179, true, (62447/500000)⟩, ⟨123, true, (61431/200000)⟩, ⟨38, true, (7857/62500)⟩, ⟨269, true, (317713/1000000)⟩, ⟨278, true, (317713/1000000)⟩, ⟨69, false, (64413/100000)⟩, ⟨69, true, (340157/1000000)⟩, ⟨578, false, (117601/250000)⟩, ⟨48, true, (158979/500000)⟩, ⟨25, true, (155323/500000)⟩, ⟨27, true, (62323/500000)⟩, ⟨157, true, (13873/125000)⟩, ⟨357, true, (84657/500000)⟩, ⟨127, true, (31121/250000)⟩, ⟨247, true, (4983/31250)⟩, ⟨789, true, (37703/250000)⟩, ⟨137, true, (65501/500000)⟩, ⟨568, true, (9467/62500)⟩, ⟨589, true, (155349/1000000)⟩, ⟨59, true, (33817/250000)⟩, ⟨146, true, (1929/6250)⟩, ⟨259, true, (300829/1000000)⟩, ⟨239, true, (374989/1000000)⟩, ⟨78, true, (313091/1000000)⟩, ⟨18, true, (186087/500000)⟩, ⟨78, false, (112411/200000)⟩, ⟨45, true, (316249/1000000)⟩, ⟨67, true, (127091/1000000)⟩, ⟨456, true, (133939/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464017/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 20, 21, 23, 24, 25, 32, 35, 37, 39, 40, 41, 42, 50, 55, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 44, 1, 29, 28, 30, 52], ⟨457, true, (132983/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 45, 2, 30, 72, 20, 21], ⟨578, true, (230567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [29, 47, 71, 31, 30, 1, 55], ⟨456, true, (27311/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [30, 48, 72, 32, 71, 20], ⟨689, true, (69893/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [44, 0, 12, 73, 79, 71, 28], ⟨236, true, (3073/25000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [45, 22, 6, 30, 80, 72, 29], ⟨237, true, (3027/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [45, 57, 21, 22, 29, 58, 55], ⟨579, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [45, 57, 70, 72, 19, 80, 32], ⟨67, true, (16059/125000)⟩⟩]
def state21 : List Endpoint := [⟨67, true, (16059/125000)⟩, ⟨579, true, (115051/1000000)⟩, ⟨237, true, (3027/15625)⟩, ⟨236, true, (3073/25000)⟩, ⟨689, true, (69893/500000)⟩, ⟨456, true, (27311/200000)⟩, ⟨578, true, (230567/1000000)⟩, ⟨457, true, (132983/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [46, 58, 71, 73, 72, 7, 6], ⟨567, true, (59009/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [46, 22, 24, 73, 74, 6, 31], ⟨467, true, (12383/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [45, 6, 15, 73, 84, 36, 80], ⟨16, true, (38839/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [44, 24, 29, 25, 86, 22, 85], ⟨27, true, (125529/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 57, 69, 70, 44, 21], ⟨568, false, (1146/3125)⟩⟩, ⟨.polynomial 35, [1, 85, 77], ⟨25, true, (311529/1000000)⟩⟩, ⟨.polynomial 36, [87, 86, 13], ⟨45, true, (318983/1000000)⟩⟩, ⟨.polynomial 0, [56, 87, 13], ⟨78, false, (17279/31250)⟩⟩]
def state22 : List Endpoint := [⟨78, false, (17279/31250)⟩, ⟨45, true, (318983/1000000)⟩, ⟨25, true, (311529/1000000)⟩, ⟨568, false, (1146/3125)⟩, ⟨27, true, (125529/1000000)⟩, ⟨16, true, (38839/200000)⟩, ⟨467, true, (12383/100000)⟩, ⟨567, true, (59009/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [5, 85, 63], ⟨18, true, (76039/200000)⟩⟩, ⟨.polynomial 38, [9, 86, 62], ⟨78, true, (39309/125000)⟩⟩, ⟨.polynomial 39, [13, 83, 77], ⟨234, true, (7723/25000)⟩⟩, ⟨.polynomial 40, [13, 81, 73], ⟨239, true, (23733/62500)⟩⟩, ⟨.polynomial 41, [84, 82, 13], ⟨259, true, (301051/1000000)⟩⟩, ⟨.polynomial 44, [78, 77, 17], ⟨389, true, (162893/500000)⟩⟩, ⟨.polynomial 45, [73, 12, 70], ⟨146, true, (30983/100000)⟩⟩, ⟨.polynomial 46, [36, 21, 69], ⟨158, true, (434551/1000000)⟩⟩]
def state23 : List Endpoint := [⟨158, true, (434551/1000000)⟩, ⟨146, true, (30983/100000)⟩, ⟨389, true, (162893/500000)⟩, ⟨259, true, (301051/1000000)⟩, ⟨239, true, (23733/62500)⟩, ⟨234, true, (7723/25000)⟩, ⟨78, true, (39309/125000)⟩, ⟨18, true, (76039/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [72, 26, 68], ⟨169, true, (155447/500000)⟩⟩, ⟨.polynomial 48, [71, 27, 42], ⟨189, true, (184353/500000)⟩⟩, ⟨.polynomial 1, [101, 97, 12, 30, 69], ⟨28, true, (118317/1000000)⟩⟩, ⟨.polynomial 49, [98, 97, 48, 10, 67], ⟨15, true, (132311/1000000)⟩⟩, ⟨.polynomial 3, [100, 96, 49, 10, 69], ⟨79, true, (15271/125000)⟩⟩, ⟨.polynomial 50, [14, 78, 1, 81, 60], ⟨59, true, (137157/1000000)⟩⟩, ⟨.polynomial 51, [83, 79, 82, 6, 61], ⟨589, true, (80167/500000)⟩⟩, ⟨.polynomial 52, [102, 76, 100, 29, 15], ⟨568, true, (38877/250000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (38877/250000)⟩, ⟨589, true, (80167/500000)⟩, ⟨59, true, (137157/1000000)⟩, ⟨79, true, (15271/125000)⟩, ⟨15, true, (132311/1000000)⟩, ⟨28, true, (118317/1000000)⟩, ⟨189, true, (184353/500000)⟩, ⟨169, true, (155447/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨568, true, (38877/250000)⟩, ⟨589, true, (80167/500000)⟩, ⟨59, true, (137157/1000000)⟩, ⟨79, true, (15271/125000)⟩, ⟨28, true, (118317/1000000)⟩, ⟨189, true, (184353/500000)⟩, ⟨169, true, (155447/500000)⟩, ⟨146, true, (30983/100000)⟩, ⟨389, true, (162893/500000)⟩, ⟨259, true, (301051/1000000)⟩, ⟨239, true, (23733/62500)⟩, ⟨234, true, (7723/25000)⟩, ⟨78, true, (39309/125000)⟩, ⟨18, true, (76039/200000)⟩, ⟨78, false, (17279/31250)⟩, ⟨45, true, (318983/1000000)⟩, ⟨25, true, (311529/1000000)⟩, ⟨568, false, (1146/3125)⟩, ⟨27, true, (125529/1000000)⟩, ⟨467, true, (12383/100000)⟩, ⟨567, true, (59009/500000)⟩, ⟨67, true, (16059/125000)⟩, ⟨579, true, (115051/1000000)⟩, ⟨456, true, (27311/200000)⟩, ⟨578, true, (230567/1000000)⟩, ⟨123, true, (61431/200000)⟩, ⟨278, true, (317713/1000000)⟩, ⟨48, true, (158979/500000)⟩, ⟨789, true, (37703/250000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464017/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52010516277/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 29, 30, 35, 38, 42, 49, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 59, [66, 28, 65, 42, 14], ⟨689, true, (142093/1000000)⟩⟩, ⟨.polynomial 12, [53, 3, 9, 70, 52, 69, 41], ⟨789, true, (75931/500000)⟩⟩, ⟨.polynomial 15, [17, 28, 52, 20, 29, 63, 40], ⟨247, true, (162681/1000000)⟩⟩, ⟨.polynomial 60, [16, 62, 8, 21, 70, 29, 40], ⟨127, true, (15857/125000)⟩⟩, ⟨.polynomial 17, [20, 51, 72, 66, 8, 27, 37], ⟨46, true, (26569/200000)⟩⟩, ⟨.polynomial 55, [18, 27, 10, 74, 72, 29, 42], ⟨157, true, (113491/1000000)⟩⟩, ⟨.polynomial 19, [17, 51, 69, 61, 31, 25, 37], ⟨267, true, (66521/500000)⟩⟩, ⟨.polynomial 62, [23, 49, 68, 73, 76, 67, 24], ⟨27, true, (126173/1000000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (126173/1000000)⟩, ⟨267, true, (66521/500000)⟩, ⟨157, true, (113491/1000000)⟩, ⟨46, true, (26569/200000)⟩, ⟨127, true, (15857/125000)⟩, ⟨247, true, (162681/1000000)⟩, ⟨789, true, (75931/500000)⟩, ⟨689, true, (142093/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [0, 77, 69], ⟨25, true, (312173/1000000)⟩⟩, ⟨.polynomial 23, [4, 75, 56], ⟨48, true, (63769/200000)⟩⟩, ⟨.polynomial 24, [48, 76, 10], ⟨56, false, (627987/1000000)⟩⟩, ⟨.polynomial 25, [80, 49, 23], ⟨578, false, (469023/1000000)⟩⟩, ⟨.polynomial 57, [33, 15, 53], ⟨69, true, (8591/25000)⟩⟩, ⟨.polynomial 63, [79, 50, 12], ⟨69, false, (320701/500000)⟩⟩, ⟨.polynomial 28, [7, 74, 56], ⟨278, true, (159521/500000)⟩⟩, ⟨.polynomial 29, [8, 74, 56], ⟨269, true, (159521/500000)⟩⟩]
def state26 : List Endpoint := [⟨269, true, (159521/500000)⟩, ⟨278, true, (159521/500000)⟩, ⟨69, false, (320701/500000)⟩, ⟨69, true, (8591/25000)⟩, ⟨578, false, (469023/1000000)⟩, ⟨56, false, (627987/1000000)⟩, ⟨48, true, (63769/200000)⟩, ⟨25, true, (312173/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [68, 30], ⟨38, true, (128201/1000000)⟩⟩, ⟨.polynomial 33, [28], ⟨123, true, (7723/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 38, 39, 87, 85, 64, 24], ⟨179, true, (31317/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [57, 43, 31, 88, 21, 84], ⟨79, true, (61423/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [58, 44, 32, 89, 59, 50], ⟨378, false, (21381/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 62, 1, 42, 36, 44, 70], ⟨457, true, (33527/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 63, 2, 43, 90, 22, 23], ⟨578, true, (234553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [37, 65, 89, 44, 38, 1, 73], ⟨456, true, (137923/1000000)⟩⟩]
def state27 : List Endpoint := [⟨456, true, (137923/1000000)⟩, ⟨578, true, (234553/1000000)⟩, ⟨457, true, (33527/250000)⟩, ⟨378, false, (21381/50000)⟩, ⟨79, true, (61423/500000)⟩, ⟨179, true, (31317/250000)⟩, ⟨123, true, (7723/25000)⟩, ⟨38, true, (128201/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [38, 66, 90, 45, 89, 22], ⟨689, true, (14227/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 0, 12, 91, 97, 89, 35], ⟨236, true, (123423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [63, 24, 6, 38, 98, 90, 36], ⟨237, true, (195873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 75, 23, 24, 36, 76, 73], ⟨579, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [63, 75, 88, 90, 20, 98, 40], ⟨67, true, (64441/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [64, 76, 89, 91, 90, 7, 6], ⟨567, true, (118739/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [64, 24, 26, 91, 92, 6, 37], ⟨467, true, (124299/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [63, 6, 15, 91, 102, 44, 98], ⟨16, true, (98769/500000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (98769/500000)⟩, ⟨467, true, (124299/1000000)⟩, ⟨567, true, (118739/1000000)⟩, ⟨67, true, (64441/500000)⟩, ⟨579, true, (4603/40000)⟩, ⟨237, true, (195873/1000000)⟩, ⟨236, true, (123423/1000000)⟩, ⟨689, true, (14227/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨16, true, (98769/500000)⟩, ⟨467, true, (124299/1000000)⟩, ⟨567, true, (118739/1000000)⟩, ⟨67, true, (64441/500000)⟩, ⟨579, true, (4603/40000)⟩, ⟨237, true, (195873/1000000)⟩, ⟨236, true, (123423/1000000)⟩, ⟨689, true, (14227/100000)⟩, ⟨456, true, (137923/1000000)⟩, ⟨578, true, (234553/1000000)⟩, ⟨457, true, (33527/250000)⟩, ⟨378, false, (21381/50000)⟩, ⟨179, true, (31317/250000)⟩, ⟨123, true, (7723/25000)⟩, ⟨38, true, (128201/1000000)⟩, ⟨278, true, (159521/500000)⟩, ⟨578, false, (469023/1000000)⟩, ⟨48, true, (63769/200000)⟩, ⟨25, true, (312173/1000000)⟩, ⟨27, true, (126173/1000000)⟩, ⟨157, true, (113491/1000000)⟩, ⟨789, true, (75931/500000)⟩, ⟨59, true, (137157/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464017/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 20, 22, 23, 24, 26, 30, 34, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [11, 35, 47, 48, 24, 16], ⟨568, false, (36593/100000)⟩⟩, ⟨.polynomial 36, [64, 63, 11], ⟨45, true, (80027/250000)⟩⟩, ⟨.polynomial 0, [33, 64, 11], ⟨78, false, (274471/500000)⟩⟩, ⟨.polynomial 37, [3, 62, 40], ⟨18, true, (191769/500000)⟩⟩, ⟨.polynomial 38, [7, 63, 39], ⟨78, true, (157441/500000)⟩⟩, ⟨.polynomial 39, [11, 60, 54], ⟨234, true, (309423/1000000)⟩⟩, ⟨.polynomial 40, [11, 58, 50], ⟨239, true, (381873/1000000)⟩⟩, ⟨.polynomial 41, [61, 59, 11], ⟨259, true, (12043/40000)⟩⟩]
def state29 : List Endpoint := [⟨259, true, (12043/40000)⟩, ⟨239, true, (381873/1000000)⟩, ⟨234, true, (309423/1000000)⟩, ⟨78, true, (157441/500000)⟩, ⟨18, true, (191769/500000)⟩, ⟨78, false, (274471/500000)⟩, ⟨45, true, (80027/250000)⟩, ⟨568, false, (36593/100000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [55, 54, 15], ⟨389, true, (32827/100000)⟩⟩, ⟨.polynomial 45, [50, 10, 47], ⟨146, true, (310299/1000000)⟩⟩, ⟨.polynomial 46, [30, 19, 46], ⟨158, true, (110261/250000)⟩⟩, ⟨.polynomial 47, [49, 23, 45], ⟨169, true, (77817/250000)⟩⟩, ⟨.polynomial 48, [48, 24, 33], ⟨189, true, (37013/100000)⟩⟩, ⟨.polynomial 1, [78, 74, 31, 27, 46], ⟨28, true, (1864/15625)⟩⟩, ⟨.polynomial 49, [75, 74, 36, 10, 44], ⟨15, true, (133653/1000000)⟩⟩, ⟨.polynomial 3, [77, 73, 37, 10, 46], ⟨79, true, (12291/100000)⟩⟩]
def state30 : List Endpoint := [⟨79, true, (12291/100000)⟩, ⟨15, true, (133653/1000000)⟩, ⟨28, true, (1864/15625)⟩, ⟨189, true, (37013/100000)⟩, ⟨169, true, (77817/250000)⟩, ⟨158, true, (110261/250000)⟩, ⟨146, true, (310299/1000000)⟩, ⟨389, true, (32827/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 50, [14, 55, 1, 58, 39], ⟨59, true, (137907/1000000)⟩⟩, ⟨.polynomial 51, [60, 56, 59, 6, 40], ⟨589, true, (162307/1000000)⟩⟩, ⟨.polynomial 52, [79, 53, 77, 27, 15], ⟨568, true, (2458/15625)⟩⟩, ⟨.polynomial 59, [78, 40, 77, 54, 16], ⟨689, true, (143303/1000000)⟩⟩, ⟨.polynomial 12, [65, 3, 11, 82, 64, 81, 53], ⟨789, true, (30473/200000)⟩⟩, ⟨.polynomial 15, [19, 36, 64, 40, 38, 75, 52], ⟨247, true, (163737/1000000)⟩⟩, ⟨.polynomial 60, [18, 74, 9, 41, 82, 37, 52], ⟨127, true, (127827/1000000)⟩⟩, ⟨.polynomial 55, [19, 27, 10, 85, 83, 32, 53], ⟨157, true, (57257/500000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (57257/500000)⟩, ⟨127, true, (127827/1000000)⟩, ⟨247, true, (163737/1000000)⟩, ⟨789, true, (30473/200000)⟩, ⟨689, true, (143303/1000000)⟩, ⟨568, true, (2458/15625)⟩, ⟨589, true, (162307/1000000)⟩, ⟨59, true, (137907/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 19, [18, 62, 80, 72, 37, 25, 49], ⟨267, true, (13351/100000)⟩⟩, ⟨.polynomial 62, [43, 60, 79, 84, 87, 78, 24], ⟨27, true, (126609/1000000)⟩⟩, ⟨.polynomial 21, [0, 88, 80], ⟨25, true, (312609/1000000)⟩⟩, ⟨.polynomial 24, [58, 86, 8], ⟨56, false, (626183/1000000)⟩⟩, ⟨.polynomial 25, [90, 59, 23], ⟨578, false, (468613/1000000)⟩⟩, ⟨.polynomial 57, [32, 13, 63], ⟨69, true, (43099/125000)⟩⟩, ⟨.polynomial 63, [89, 60, 10], ⟨69, false, (10003/15625)⟩⟩, ⟨.polynomial 29, [6, 83, 65], ⟨269, true, (31951/100000)⟩⟩]
def state32 : List Endpoint := [⟨269, true, (31951/100000)⟩, ⟨69, false, (10003/15625)⟩, ⟨69, true, (43099/125000)⟩, ⟨578, false, (468613/1000000)⟩, ⟨56, false, (626183/1000000)⟩, ⟨25, true, (312609/1000000)⟩, ⟨27, true, (126609/1000000)⟩, ⟨267, true, (13351/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 31, [77, 29], ⟨38, true, (16161/125000)⟩⟩, ⟨.polynomial 33, [27], ⟨123, true, (309423/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [6, 36, 37, 96, 94, 73, 22], ⟨179, true, (15677/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [66, 44, 30, 97, 18, 93], ⟨79, true, (123179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [67, 45, 31, 98, 68, 60], ⟨378, false, (427609/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 71, 1, 40, 35, 45, 79], ⟨457, true, (26927/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 72, 2, 41, 99, 19, 20], ⟨578, true, (236281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [36, 74, 98, 42, 37, 1, 82], ⟨456, true, (138529/1000000)⟩⟩]
def state33 : List Endpoint := [⟨456, true, (138529/1000000)⟩, ⟨578, true, (236281/1000000)⟩, ⟨457, true, (26927/200000)⟩, ⟨378, false, (427609/1000000)⟩, ⟨79, true, (123179/1000000)⟩, ⟨179, true, (15677/125000)⟩, ⟨123, true, (309423/1000000)⟩, ⟨38, true, (16161/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨456, true, (138529/1000000)⟩, ⟨578, true, (236281/1000000)⟩, ⟨457, true, (26927/200000)⟩, ⟨378, false, (427609/1000000)⟩, ⟨79, true, (123179/1000000)⟩, ⟨179, true, (15677/125000)⟩, ⟨123, true, (309423/1000000)⟩, ⟨38, true, (16161/125000)⟩, ⟨269, true, (31951/100000)⟩, ⟨69, true, (43099/125000)⟩, ⟨578, false, (468613/1000000)⟩, ⟨25, true, (312609/1000000)⟩, ⟨27, true, (126609/1000000)⟩, ⟨267, true, (13351/100000)⟩, ⟨157, true, (57257/500000)⟩, ⟨127, true, (127827/1000000)⟩, ⟨247, true, (163737/1000000)⟩, ⟨789, true, (30473/200000)⟩, ⟨59, true, (137907/1000000)⟩, ⟨28, true, (1864/15625)⟩, ⟨146, true, (310299/1000000)⟩, ⟨259, true, (12043/40000)⟩, ⟨239, true, (381873/1000000)⟩, ⟨78, true, (157441/500000)⟩, ⟨18, true, (191769/500000)⟩, ⟨78, false, (274471/500000)⟩, ⟨67, true, (64441/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464017/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 23, 26, 30, 32, 33, 35, 36, 37, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [25, 39, 62, 26, 61, 17], ⟨689, true, (35847/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [35, 0, 10, 63, 69, 61, 23], ⟨236, true, (2473/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [36, 1, 11, 64, 21, 57], ⟨268, true, (2911/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [37, 20, 7, 26, 71, 63, 25], ⟨237, true, (98389/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [37, 49, 19, 20, 25, 50, 47], ⟨579, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [37, 49, 2, 63, 17, 71, 28], ⟨67, true, (129001/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [38, 50, 3, 64, 63, 8, 7], ⟨567, true, (59533/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 21, 22, 64, 65, 7, 27], ⟨467, true, (124499/1000000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (124499/1000000)⟩, ⟨567, true, (59533/500000)⟩, ⟨67, true, (129001/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨237, true, (98389/500000)⟩, ⟨268, true, (2911/31250)⟩, ⟨236, true, (2473/20000)⟩, ⟨689, true, (35847/250000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [38, 7, 16, 5, 75, 32, 71], ⟨16, true, (19891/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 48, 60, 61, 37, 19], ⟨568, false, (5714/15625)⟩⟩, ⟨.polynomial 36, [76, 75, 12], ⟨45, true, (64127/200000)⟩⟩, ⟨.polynomial 0, [46, 76, 12], ⟨78, false, (273607/500000)⟩⟩, ⟨.polynomial 37, [3, 74, 53], ⟨18, true, (38491/100000)⟩⟩, ⟨.polynomial 38, [7, 75, 52], ⟨78, true, (315001/1000000)⟩⟩, ⟨.polynomial 39, [12, 72, 67], ⟨234, true, (6193/20000)⟩⟩, ⟨.polynomial 40, [11, 71, 63], ⟨239, true, (191389/500000)⟩⟩]
def state35 : List Endpoint := [⟨239, true, (191389/500000)⟩, ⟨234, true, (6193/20000)⟩, ⟨78, true, (315001/1000000)⟩, ⟨18, true, (38491/100000)⟩, ⟨78, false, (273607/500000)⟩, ⟨45, true, (64127/200000)⟩, ⟨568, false, (5714/15625)⟩, ⟨16, true, (19891/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 41, [73, 72, 11], ⟨259, true, (301077/1000000)⟩⟩, ⟨.polynomial 42, [30, 14, 56], ⟨278, true, (159831/500000)⟩⟩, ⟨.polynomial 44, [69, 68, 17], ⟨389, true, (82347/250000)⟩⟩, ⟨.polynomial 45, [64, 11, 61], ⟨146, true, (310499/1000000)⟩⟩, ⟨.polynomial 46, [34, 21, 60], ⟨158, true, (88759/200000)⟩⟩, ⟨.polynomial 47, [63, 26, 59], ⟨169, true, (38927/125000)⟩⟩, ⟨.polynomial 48, [62, 27, 39], ⟨189, true, (370781/1000000)⟩⟩, ⟨.polynomial 1, [91, 87, 34, 30, 60], ⟨28, true, (29937/250000)⟩⟩]
def state36 : List Endpoint := [⟨28, true, (29937/250000)⟩, ⟨189, true, (370781/1000000)⟩, ⟨169, true, (38927/125000)⟩, ⟨158, true, (88759/200000)⟩, ⟨146, true, (310499/1000000)⟩, ⟨389, true, (82347/250000)⟩, ⟨278, true, (159831/500000)⟩, ⟨259, true, (301077/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [88, 87, 42, 11, 58], ⟨15, true, (67099/500000)⟩⟩, ⟨.polynomial 3, [90, 86, 43, 11, 60], ⟨79, true, (61599/500000)⟩⟩, ⟨.polynomial 50, [15, 69, 1, 72, 53], ⟨59, true, (138233/1000000)⟩⟩, ⟨.polynomial 51, [74, 70, 73, 6, 54], ⟨589, true, (163143/1000000)⟩⟩, ⟨.polynomial 64, [4, 27, 90, 83, 62], ⟨268, true, (46613/500000)⟩⟩, ⟨.polynomial 52, [93, 68, 91, 30, 17], ⟨568, true, (79051/500000)⟩⟩, ⟨.polynomial 59, [92, 47, 91, 69, 18], ⟨689, true, (143841/1000000)⟩⟩, ⟨.polynomial 12, [80, 4, 12, 96, 79, 95, 68], ⟨789, true, (152587/1000000)⟩⟩]
def state37 : List Endpoint := [⟨789, true, (152587/1000000)⟩, ⟨689, true, (143841/1000000)⟩, ⟨568, true, (79051/500000)⟩, ⟨268, true, (46613/500000)⟩, ⟨589, true, (163143/1000000)⟩, ⟨59, true, (138233/1000000)⟩, ⟨79, true, (61599/500000)⟩, ⟨15, true, (67099/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [19, 88, 9, 44, 95, 14, 66], ⟨127, true, (128317/1000000)⟩⟩, ⟨.polynomial 55, [20, 28, 10, 98, 96, 34, 67], ⟨157, true, (114947/1000000)⟩⟩, ⟨.polynomial 19, [19, 76, 93, 86, 40, 26, 63], ⟨267, true, (33419/250000)⟩⟩, ⟨.polynomial 62, [46, 74, 92, 97, 100, 6, 25], ⟨27, true, (63429/500000)⟩⟩, ⟨.polynomial 21, [0, 101, 93], ⟨25, true, (156429/500000)⟩⟩, ⟨.polynomial 24, [72, 99, 7], ⟨56, false, (625393/1000000)⟩⟩, ⟨.polynomial 25, [103, 73, 24], ⟨578, false, (234247/500000)⟩⟩, ⟨.polynomial 57, [33, 13, 77], ⟨69, true, (345199/1000000)⟩⟩]
def state38 : List Endpoint := [⟨69, true, (345199/1000000)⟩, ⟨578, false, (234247/500000)⟩, ⟨56, false, (625393/1000000)⟩, ⟨25, true, (156429/500000)⟩, ⟨27, true, (63429/500000)⟩, ⟨267, true, (33419/250000)⟩, ⟨157, true, (114947/1000000)⟩, ⟨127, true, (128317/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨69, true, (345199/1000000)⟩, ⟨578, false, (234247/500000)⟩, ⟨56, false, (625393/1000000)⟩, ⟨25, true, (156429/500000)⟩, ⟨27, true, (63429/500000)⟩, ⟨267, true, (33419/250000)⟩, ⟨157, true, (114947/1000000)⟩, ⟨127, true, (128317/1000000)⟩, ⟨789, true, (152587/1000000)⟩, ⟨689, true, (143841/1000000)⟩, ⟨568, true, (79051/500000)⟩, ⟨589, true, (163143/1000000)⟩, ⟨59, true, (138233/1000000)⟩, ⟨28, true, (29937/250000)⟩, ⟨169, true, (38927/125000)⟩, ⟨146, true, (310499/1000000)⟩, ⟨259, true, (301077/1000000)⟩, ⟨239, true, (191389/500000)⟩, ⟨234, true, (6193/20000)⟩, ⟨78, true, (315001/1000000)⟩, ⟨18, true, (38491/100000)⟩, ⟨78, false, (273607/500000)⟩, ⟨45, true, (64127/200000)⟩, ⟨567, true, (59533/500000)⟩, ⟨67, true, (129001/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨456, true, (138529/1000000)⟩, ⟨578, true, (236281/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464017/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 20, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 40, 41, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 63, [62, 34, 9], ⟨69, false, (319827/500000)⟩⟩, ⟨.polynomial 29, [6, 57, 39], ⟨269, true, (79919/250000)⟩⟩, ⟨.polynomial 31, [51, 23], ⟨38, true, (129759/1000000)⟩⟩, ⟨.polynomial 33, [21], ⟨123, true, (6193/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [6, 27, 28, 69, 67, 47, 18], ⟨179, true, (125479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [40, 32, 24, 70, 17, 66], ⟨79, true, (24663/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [41, 33, 25, 71, 42, 35], ⟨378, false, (85521/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 45, 1, 31, 29, 33, 53], ⟨457, true, (134873/1000000)⟩⟩]
def state39 : List Endpoint := [⟨457, true, (134873/1000000)⟩, ⟨378, false, (85521/200000)⟩, ⟨79, true, (24663/200000)⟩, ⟨179, true, (125479/1000000)⟩, ⟨123, true, (6193/20000)⟩, ⟨38, true, (129759/1000000)⟩, ⟨269, true, (79919/250000)⟩, ⟨69, false, (319827/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 46, 2, 32, 72, 18, 19], ⟨578, true, (237033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [30, 48, 71, 33, 31, 1, 56], ⟨456, true, (138803/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [31, 49, 72, 34, 71, 18], ⟨689, true, (71939/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [45, 0, 11, 73, 46, 23], ⟨56, false, (624949/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [46, 1, 12, 74, 80, 72, 29], ⟨236, true, (61873/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [47, 2, 13, 75, 26, 68], ⟨268, true, (93293/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [48, 22, 8, 33, 82, 74, 31], ⟨237, true, (98571/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [48, 59, 1, 73, 19, 81, 34], ⟨67, true, (129053/1000000)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (129053/1000000)⟩, ⟨237, true, (98571/500000)⟩, ⟨268, true, (93293/1000000)⟩, ⟨236, true, (61873/500000)⟩, ⟨56, false, (624949/1000000)⟩, ⟨689, true, (71939/500000)⟩, ⟨456, true, (138803/1000000)⟩, ⟨578, true, (237033/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [49, 60, 2, 74, 73, 8, 7], ⟨567, true, (59607/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [49, 23, 24, 74, 75, 7, 32], ⟨467, true, (124591/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [49, 7, 16, 4, 85, 38, 81], ⟨16, true, (39893/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 58, 70, 71, 48, 20], ⟨568, false, (91407/250000)⟩⟩, ⟨.polynomial 36, [86, 85, 12], ⟨45, true, (320873/1000000)⟩⟩, ⟨.polynomial 0, [56, 86, 12], ⟨78, false, (273231/500000)⟩⟩, ⟨.polynomial 37, [3, 84, 63], ⟨18, true, (77093/200000)⟩⟩, ⟨.polynomial 38, [7, 85, 62], ⟨78, true, (315053/1000000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (315053/1000000)⟩, ⟨18, true, (77093/200000)⟩, ⟨78, false, (273231/500000)⟩, ⟨45, true, (320873/1000000)⟩, ⟨568, false, (91407/250000)⟩, ⟨16, true, (39893/200000)⟩, ⟨467, true, (124591/1000000)⟩, ⟨567, true, (59607/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 39, [11, 82, 77], ⟨234, true, (154873/500000)⟩⟩, ⟨.polynomial 40, [10, 81, 73], ⟨239, true, (191571/500000)⟩⟩, ⟨.polynomial 42, [31, 12, 65], ⟨278, true, (319969/1000000)⟩⟩, ⟨.polynomial 44, [78, 77, 16], ⟨389, true, (164939/500000)⟩⟩, ⟨.polynomial 45, [73, 10, 70], ⟨146, true, (310591/1000000)⟩⟩, ⟨.polynomial 46, [35, 20, 69], ⟨158, true, (22249/50000)⟩⟩, ⟨.polynomial 47, [72, 25, 68], ⟨169, true, (311479/1000000)⟩⟩, ⟨.polynomial 48, [71, 26, 39], ⟨189, true, (185533/500000)⟩⟩]
def state42 : List Endpoint := [⟨189, true, (185533/500000)⟩, ⟨169, true, (311479/1000000)⟩, ⟨158, true, (22249/50000)⟩, ⟨146, true, (310591/1000000)⟩, ⟨389, true, (164939/500000)⟩, ⟨278, true, (319969/1000000)⟩, ⟨239, true, (191571/500000)⟩, ⟨234, true, (154873/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨189, true, (185533/500000)⟩, ⟨169, true, (311479/1000000)⟩, ⟨158, true, (22249/50000)⟩, ⟨146, true, (310591/1000000)⟩, ⟨389, true, (164939/500000)⟩, ⟨278, true, (319969/1000000)⟩, ⟨239, true, (191571/500000)⟩, ⟨234, true, (154873/500000)⟩, ⟨78, true, (315053/1000000)⟩, ⟨18, true, (77093/200000)⟩, ⟨78, false, (273231/500000)⟩, ⟨45, true, (320873/1000000)⟩, ⟨568, false, (91407/250000)⟩, ⟨467, true, (124591/1000000)⟩, ⟨567, true, (59607/500000)⟩, ⟨67, true, (129053/1000000)⟩, ⟨56, false, (624949/1000000)⟩, ⟨689, true, (71939/500000)⟩, ⟨456, true, (138803/1000000)⟩, ⟨578, true, (237033/1000000)⟩, ⟨123, true, (6193/20000)⟩, ⟨38, true, (129759/1000000)⟩, ⟨25, true, (156429/500000)⟩, ⟨27, true, (63429/500000)⟩, ⟨789, true, (152587/1000000)⟩, ⟨59, true, (138233/1000000)⟩, ⟨259, true, (301077/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464017/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21, 22, 23, 28, 29, 35, 36, 40, 44, 48, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 1, [68, 64, 22, 21, 37], ⟨28, true, (119953/1000000)⟩⟩, ⟨.polynomial 49, [65, 64, 26, 10, 35], ⟨15, true, (33607/250000)⟩⟩, ⟨.polynomial 3, [67, 63, 27, 10, 37], ⟨79, true, (123323/1000000)⟩⟩, ⟨.polynomial 50, [14, 46, 1, 49, 31], ⟨59, true, (1107/8000)⟩⟩, ⟨.polynomial 51, [51, 47, 50, 6, 32], ⟨589, true, (163503/1000000)⟩⟩, ⟨.polynomial 64, [4, 22, 67, 60, 39], ⟨268, true, (93327/1000000)⟩⟩, ⟨.polynomial 52, [70, 45, 68, 25, 16], ⟨568, true, (9903/62500)⟩⟩, ⟨.polynomial 59, [69, 31, 68, 46, 17], ⟨689, true, (36019/250000)⟩⟩]
def state43 : List Endpoint := [⟨689, true, (36019/250000)⟩, ⟨568, true, (9903/62500)⟩, ⟨268, true, (93327/1000000)⟩, ⟨589, true, (163503/1000000)⟩, ⟨59, true, (1107/8000)⟩, ⟨79, true, (123323/1000000)⟩, ⟨15, true, (33607/250000)⟩, ⟨28, true, (119953/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 12, [57, 4, 12, 73, 56, 72, 45], ⟨789, true, (38171/250000)⟩⟩, ⟨.polynomial 60, [18, 65, 9, 32, 72, 14, 43], ⟨127, true, (25711/200000)⟩⟩, ⟨.polynomial 55, [19, 37, 10, 75, 73, 29, 44], ⟨157, true, (11513/100000)⟩⟩, ⟨.polynomial 19, [18, 53, 70, 63, 31, 24, 41], ⟨267, true, (133751/1000000)⟩⟩, ⟨.polynomial 62, [34, 51, 69, 74, 77, 6, 24], ⟨27, true, (126971/1000000)⟩⟩, ⟨.polynomial 21, [0, 78, 70], ⟨25, true, (312971/1000000)⟩⟩, ⟨.polynomial 25, [79, 49, 22], ⟨578, false, (234221/500000)⟩⟩, ⟨.polynomial 57, [30, 12, 53], ⟨69, true, (10793/31250)⟩⟩]
def state44 : List Endpoint := [⟨69, true, (10793/31250)⟩, ⟨578, false, (234221/500000)⟩, ⟨25, true, (312971/1000000)⟩, ⟨27, true, (126971/1000000)⟩, ⟨267, true, (133751/1000000)⟩, ⟨157, true, (11513/100000)⟩, ⟨127, true, (25711/200000)⟩, ⟨789, true, (38171/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 63, [78, 50, 8], ⟨69, false, (639419/1000000)⟩⟩, ⟨.polynomial 29, [5, 73, 55], ⟨269, true, (319751/1000000)⟩⟩, ⟨.polynomial 31, [67, 28], ⟨38, true, (32491/250000)⟩⟩, ⟨.polynomial 33, [26], ⟨123, true, (154873/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [36, 34, 35, 85, 83, 63, 21], ⟨179, true, (15689/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [56, 40, 29, 86, 17, 82], ⟨79, true, (987/8000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [57, 41, 30, 87, 58, 51], ⟨378, false, (106901/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 61, 1, 38, 34, 41, 69], ⟨457, true, (6749/50000)⟩⟩]
def state45 : List Endpoint := [⟨457, true, (6749/50000)⟩, ⟨378, false, (106901/250000)⟩, ⟨79, true, (987/8000)⟩, ⟨179, true, (15689/125000)⟩, ⟨123, true, (154873/500000)⟩, ⟨38, true, (32491/250000)⟩, ⟨269, true, (319751/1000000)⟩, ⟨69, false, (639419/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 62, 2, 39, 88, 17, 19], ⟨578, true, (237361/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [35, 64, 87, 40, 36, 1, 72], ⟨456, true, (5557/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [36, 65, 88, 41, 87, 17], ⟨689, true, (144093/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [61, 0, 11, 89, 62, 23], ⟨56, false, (624719/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 1, 12, 90, 96, 88, 34], ⟨236, true, (24757/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [63, 2, 13, 91, 28, 84], ⟨268, true, (23339/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [64, 21, 8, 38, 98, 90, 36], ⟨237, true, (19729/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [64, 75, 1, 89, 18, 97, 39], ⟨67, true, (32269/250000)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (32269/250000)⟩, ⟨237, true, (19729/100000)⟩, ⟨268, true, (23339/250000)⟩, ⟨236, true, (24757/200000)⟩, ⟨56, false, (624719/1000000)⟩, ⟨689, true, (144093/1000000)⟩, ⟨456, true, (5557/40000)⟩, ⟨578, true, (237361/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨67, true, (32269/250000)⟩, ⟨237, true, (19729/100000)⟩, ⟨268, true, (23339/250000)⟩, ⟨236, true, (24757/200000)⟩, ⟨56, false, (624719/1000000)⟩, ⟨689, true, (144093/1000000)⟩, ⟨456, true, (5557/40000)⟩, ⟨578, true, (237361/1000000)⟩, ⟨457, true, (6749/50000)⟩, ⟨378, false, (106901/250000)⟩, ⟨179, true, (15689/125000)⟩, ⟨123, true, (154873/500000)⟩, ⟨38, true, (32491/250000)⟩, ⟨269, true, (319751/1000000)⟩, ⟨578, false, (234221/500000)⟩, ⟨25, true, (312971/1000000)⟩, ⟨27, true, (126971/1000000)⟩, ⟨267, true, (133751/1000000)⟩, ⟨157, true, (11513/100000)⟩, ⟨127, true, (25711/200000)⟩, ⟨789, true, (38171/250000)⟩, ⟨59, true, (1107/8000)⟩, ⟨146, true, (310591/1000000)⟩, ⟨18, true, (77093/200000)⟩, ⟨259, true, (301077/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464017/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (244002875433/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 28, 35, 41, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [31, 42, 2, 56, 55, 8, 7], ⟨567, true, (1491/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [31, 19, 20, 56, 57, 7, 23], ⟨467, true, (124633/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [31, 7, 15, 4, 67, 25, 63], ⟨16, true, (199693/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 40, 52, 53, 30, 17], ⟨568, false, (182799/500000)⟩⟩, ⟨.polynomial 36, [68, 67, 12], ⟨45, true, (16049/50000)⟩⟩, ⟨.polynomial 0, [38, 68, 12], ⟨78, false, (273067/500000)⟩⟩, ⟨.polynomial 37, [3, 66, 45], ⟨18, true, (385693/1000000)⟩⟩, ⟨.polynomial 38, [7, 67, 44], ⟨78, true, (78769/250000)⟩⟩]
def state47 : List Endpoint := [⟨78, true, (78769/250000)⟩, ⟨18, true, (385693/1000000)⟩, ⟨78, false, (273067/500000)⟩, ⟨45, true, (16049/50000)⟩, ⟨568, false, (182799/500000)⟩, ⟨16, true, (199693/1000000)⟩, ⟨467, true, (124633/1000000)⟩, ⟨567, true, (1491/12500)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 39, [11, 64, 59], ⟨234, true, (61957/200000)⟩⟩, ⟨.polynomial 40, [10, 63, 55], ⟨239, true, (38329/100000)⟩⟩, ⟨.polynomial 42, [27, 12, 47], ⟨278, true, (320107/1000000)⟩⟩, ⟨.polynomial 44, [60, 59, 16], ⟨389, true, (330093/1000000)⟩⟩, ⟨.polynomial 45, [55, 10, 52], ⟨146, true, (310633/1000000)⟩⟩, ⟨.polynomial 46, [31, 20, 51], ⟨158, true, (445491/1000000)⟩⟩, ⟨.polynomial 47, [54, 24, 50], ⟨169, true, (38939/125000)⟩⟩, ⟨.polynomial 48, [53, 25, 35], ⟨189, true, (92799/250000)⟩⟩]
def state48 : List Endpoint := [⟨189, true, (92799/250000)⟩, ⟨169, true, (38939/125000)⟩, ⟨158, true, (445491/1000000)⟩, ⟨146, true, (310633/1000000)⟩, ⟨389, true, (330093/1000000)⟩, ⟨278, true, (320107/1000000)⟩, ⟨239, true, (38329/100000)⟩, ⟨234, true, (61957/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 1, [82, 78, 31, 28, 51], ⟨28, true, (60021/500000)⟩⟩, ⟨.polynomial 49, [79, 78, 38, 10, 49], ⟨15, true, (134527/1000000)⟩⟩, ⟨.polynomial 3, [81, 77, 39, 10, 51], ⟨79, true, (61689/500000)⟩⟩, ⟨.polynomial 50, [14, 60, 1, 63, 45], ⟨59, true, (69219/500000)⟩⟩, ⟨.polynomial 51, [65, 61, 64, 6, 46], ⟨589, true, (163659/1000000)⟩⟩, ⟨.polynomial 64, [4, 26, 81, 74, 53], ⟨268, true, (93371/1000000)⟩⟩, ⟨.polynomial 52, [84, 59, 82, 29, 16], ⟨568, true, (158599/1000000)⟩⟩, ⟨.polynomial 59, [83, 43, 82, 60, 17], ⟨689, true, (7209/50000)⟩⟩]
def state49 : List Endpoint := [⟨689, true, (7209/50000)⟩, ⟨568, true, (158599/1000000)⟩, ⟨268, true, (93371/1000000)⟩, ⟨589, true, (163659/1000000)⟩, ⟨59, true, (69219/500000)⟩, ⟨79, true, (61689/500000)⟩, ⟨15, true, (134527/1000000)⟩, ⟨28, true, (60021/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 12, [71, 4, 12, 87, 70, 86, 59], ⟨789, true, (152727/1000000)⟩⟩, ⟨.polynomial 60, [18, 79, 9, 41, 86, 14, 57], ⟨127, true, (6433/50000)⟩⟩, ⟨.polynomial 55, [19, 51, 10, 89, 87, 33, 58], ⟨157, true, (115209/1000000)⟩⟩, ⟨.polynomial 19, [18, 67, 84, 77, 38, 25, 55], ⟨267, true, (16723/125000)⟩⟩, ⟨.polynomial 62, [43, 65, 83, 88, 91, 6, 24], ⟨27, true, (127021/1000000)⟩⟩, ⟨.polynomial 21, [0, 92, 84], ⟨25, true, (313021/1000000)⟩⟩, ⟨.polynomial 25, [93, 63, 22], ⟨578, false, (468419/1000000)⟩⟩, ⟨.polynomial 57, [31, 12, 67], ⟨69, true, (172727/500000)⟩⟩]
def state50 : List Endpoint := [⟨69, true, (172727/500000)⟩, ⟨578, false, (468419/1000000)⟩, ⟨25, true, (313021/1000000)⟩, ⟨27, true, (127021/1000000)⟩, ⟨267, true, (16723/125000)⟩, ⟨157, true, (115209/1000000)⟩, ⟨127, true, (6433/50000)⟩, ⟨789, true, (152727/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 63, [92, 64, 8], ⟨69, false, (127863/200000)⟩⟩, ⟨.polynomial 29, [5, 87, 69], ⟨269, true, (39973/125000)⟩⟩, ⟨.polynomial 31, [81, 28], ⟨38, true, (65027/500000)⟩⟩, ⟨.polynomial 33, [26], ⟨123, true, (61957/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [40, 35, 36, 99, 97, 77, 21], ⟨179, true, (125529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [70, 44, 29, 100, 17, 96], ⟨79, true, (123401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [71, 45, 30, 101, 72, 65], ⟨378, false, (427603/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 75, 1, 39, 34, 45, 83], ⟨457, true, (33757/250000)⟩⟩]
def state51 : List Endpoint := [⟨457, true, (33757/250000)⟩, ⟨378, false, (427603/1000000)⟩, ⟨79, true, (123401/1000000)⟩, ⟨179, true, (125529/1000000)⟩, ⟨123, true, (61957/200000)⟩, ⟨38, true, (65027/500000)⟩, ⟨269, true, (39973/125000)⟩, ⟨69, false, (127863/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨457, true, (33757/250000)⟩, ⟨378, false, (427603/1000000)⟩, ⟨79, true, (123401/1000000)⟩, ⟨179, true, (125529/1000000)⟩, ⟨123, true, (61957/200000)⟩, ⟨38, true, (65027/500000)⟩, ⟨269, true, (39973/125000)⟩, ⟨69, false, (127863/200000)⟩, ⟨69, true, (172727/500000)⟩, ⟨578, false, (468419/1000000)⟩, ⟨25, true, (313021/1000000)⟩, ⟨27, true, (127021/1000000)⟩, ⟨267, true, (16723/125000)⟩, ⟨157, true, (115209/1000000)⟩, ⟨127, true, (6433/50000)⟩, ⟨789, true, (152727/1000000)⟩, ⟨568, true, (158599/1000000)⟩, ⟨589, true, (163659/1000000)⟩, ⟨59, true, (69219/500000)⟩, ⟨28, true, (60021/500000)⟩, ⟨146, true, (310633/1000000)⟩, ⟨239, true, (38329/100000)⟩, ⟨78, true, (78769/250000)⟩, ⟨18, true, (385693/1000000)⟩, ⟨78, false, (273067/500000)⟩, ⟨45, true, (16049/50000)⟩, ⟨67, true, (32269/250000)⟩, ⟨259, true, (301077/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464017/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 23, 27, 30, 32, 33, 34, 35, 40, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 38, 2, 26, 64, 16, 17], ⟨578, true, (3711/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [25, 40, 63, 27, 26, 1, 48], ⟨456, true, (138979/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [26, 41, 64, 28, 63, 17], ⟨689, true, (144187/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [38, 0, 11, 65, 71, 63, 24], ⟨236, true, (123801/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [39, 1, 12, 66, 23, 59], ⟨268, true, (93383/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [40, 20, 7, 27, 73, 65, 26], ⟨237, true, (197351/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [40, 50, 1, 64, 17, 72, 28], ⟨67, true, (64543/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [40, 20, 21, 64, 65, 5, 27], ⟨467, true, (31163/250000)⟩⟩]
def state52 : List Endpoint := [⟨467, true, (31163/250000)⟩, ⟨67, true, (64543/500000)⟩, ⟨237, true, (197351/1000000)⟩, ⟨268, true, (93383/1000000)⟩, ⟨236, true, (123801/1000000)⟩, ⟨689, true, (144187/1000000)⟩, ⟨456, true, (138979/1000000)⟩, ⟨578, true, (3711/15625)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [40, 5, 14, 3, 75, 31, 71], ⟨16, true, (199787/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 48, 60, 61, 39, 18], ⟨568, false, (73117/200000)⟩⟩, ⟨.polynomial 36, [76, 75, 10], ⟨45, true, (80257/250000)⟩⟩, ⟨.polynomial 0, [47, 76, 10], ⟨78, false, (545991/1000000)⟩⟩, ⟨.polynomial 37, [3, 74, 53], ⟨18, true, (385787/1000000)⟩⟩, ⟨.polynomial 38, [6, 75, 52], ⟨78, true, (157543/500000)⟩⟩, ⟨.polynomial 39, [10, 72, 67], ⟨234, true, (309801/1000000)⟩⟩, ⟨.polynomial 40, [9, 71, 63], ⟨239, true, (383351/1000000)⟩⟩]
def state53 : List Endpoint := [⟨239, true, (383351/1000000)⟩, ⟨234, true, (309801/1000000)⟩, ⟨78, true, (157543/500000)⟩, ⟨18, true, (385787/1000000)⟩, ⟨78, false, (545991/1000000)⟩, ⟨45, true, (80257/250000)⟩, ⟨568, false, (73117/200000)⟩, ⟨16, true, (199787/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 42, [28, 11, 55], ⟨278, true, (320167/1000000)⟩⟩, ⟨.polynomial 44, [68, 67, 14], ⟨389, true, (330187/1000000)⟩⟩, ⟨.polynomial 45, [63, 10, 60], ⟨146, true, (77663/250000)⟩⟩, ⟨.polynomial 48, [59, 22, 34], ⟨189, true, (46407/125000)⟩⟩, ⟨.polynomial 1, [88, 84, 30, 25, 57], ⟨28, true, (60041/500000)⟩⟩, ⟨.polynomial 49, [85, 84, 39, 8, 56], ⟨15, true, (134569/1000000)⟩⟩, ⟨.polynomial 3, [87, 83, 40, 8, 58], ⟨79, true, (61701/500000)⟩⟩, ⟨.polynomial 50, [12, 66, 1, 69, 52], ⟨59, true, (27693/200000)⟩⟩]
def state54 : List Endpoint := [⟨59, true, (27693/200000)⟩, ⟨79, true, (61701/500000)⟩, ⟨15, true, (134569/1000000)⟩, ⟨28, true, (60041/500000)⟩, ⟨189, true, (46407/125000)⟩, ⟨146, true, (77663/250000)⟩, ⟨389, true, (330187/1000000)⟩, ⟨278, true, (320167/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 64, [3, 21, 86, 79, 59], ⟨268, true, (9339/100000)⟩⟩, ⟨.polynomial 59, [87, 40, 86, 64, 13], ⟨689, true, (5769/40000)⟩⟩, ⟨.polynomial 12, [75, 2, 8, 91, 74, 90, 63], ⟨789, true, (76373/500000)⟩⟩, ⟨.polynomial 60, [14, 83, 7, 38, 90, 10, 62], ⟨127, true, (128707/1000000)⟩⟩, ⟨.polynomial 55, [15, 56, 8, 93, 91, 27, 63], ⟨157, true, (115243/1000000)⟩⟩, ⟨.polynomial 19, [14, 71, 88, 81, 33, 21, 60], ⟨267, true, (66899/500000)⟩⟩, ⟨.polynomial 62, [40, 69, 87, 92, 95, 5, 20], ⟨27, true, (127043/1000000)⟩⟩, ⟨.polynomial 21, [0, 96, 88], ⟨25, true, (313043/1000000)⟩⟩]
def state55 : List Endpoint := [⟨25, true, (313043/1000000)⟩, ⟨27, true, (127043/1000000)⟩, ⟨267, true, (66899/500000)⟩, ⟨157, true, (115243/1000000)⟩, ⟨127, true, (128707/1000000)⟩, ⟨789, true, (76373/500000)⟩, ⟨689, true, (5769/40000)⟩, ⟨268, true, (9339/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨25, true, (313043/1000000)⟩, ⟨27, true, (127043/1000000)⟩, ⟨267, true, (66899/500000)⟩, ⟨157, true, (115243/1000000)⟩, ⟨127, true, (128707/1000000)⟩, ⟨789, true, (76373/500000)⟩, ⟨689, true, (5769/40000)⟩, ⟨59, true, (27693/200000)⟩, ⟨79, true, (61701/500000)⟩, ⟨28, true, (60041/500000)⟩, ⟨146, true, (77663/250000)⟩, ⟨239, true, (383351/1000000)⟩, ⟨234, true, (309801/1000000)⟩, ⟨78, true, (157543/500000)⟩, ⟨18, true, (385787/1000000)⟩, ⟨78, false, (545991/1000000)⟩, ⟨45, true, (80257/250000)⟩, ⟨67, true, (64543/500000)⟩, ⟨456, true, (138979/1000000)⟩, ⟨578, true, (3711/15625)⟩, ⟨259, true, (301077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 16, 17, 18, 19, 20, 21, 25, 30, 31, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 57, [17, 8, 29], ⟨69, true, (21593/62500)⟩⟩, ⟨.polynomial 63, [53, 27, 7], ⟨69, false, (63927/100000)⟩⟩, ⟨.polynomial 29, [4, 48, 31], ⟨269, true, (159899/500000)⟩⟩, ⟨.polynomial 31, [42, 18], ⟨38, true, (130093/1000000)⟩⟩, ⟨.polynomial 33, [16], ⟨123, true, (309801/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [32, 24, 18, 60, 12, 56], ⟨79, true, (30853/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 35, 0, 23, 22, 24, 42], ⟨457, true, (135049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [22, 37, 59, 24, 23, 0, 44], ⟨456, true, (69501/500000)⟩⟩]
def state56 : List Endpoint := [⟨456, true, (69501/500000)⟩, ⟨457, true, (135049/1000000)⟩, ⟨79, true, (30853/250000)⟩, ⟨123, true, (309801/1000000)⟩, ⟨38, true, (130093/1000000)⟩, ⟨269, true, (159899/500000)⟩, ⟨69, false, (63927/100000)⟩, ⟨69, true, (21593/62500)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [23, 38, 60, 25, 59, 13], ⟨689, true, (36057/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [35, 0, 8, 61, 67, 59, 20], ⟨236, true, (123807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [36, 1, 9, 62, 19, 55], ⟨268, true, (23349/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [36, 45, 0, 59, 12, 67, 24], ⟨67, true, (129091/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [36, 15, 16, 59, 60, 4, 22], ⟨467, true, (6233/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [36, 4, 10, 2, 70, 27, 66], ⟨16, true, (99913/500000)⟩⟩, ⟨.polynomial 36, [70, 69, 7], ⟨45, true, (321049/1000000)⟩⟩, ⟨.polynomial 37, [1, 67, 46], ⟨18, true, (192913/500000)⟩⟩]
def state57 : List Endpoint := [⟨18, true, (192913/500000)⟩, ⟨45, true, (321049/1000000)⟩, ⟨16, true, (99913/500000)⟩, ⟨467, true, (6233/50000)⟩, ⟨67, true, (129091/1000000)⟩, ⟨268, true, (23349/250000)⟩, ⟨236, true, (123807/1000000)⟩, ⟨689, true, (36057/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨18, true, (192913/500000)⟩, ⟨45, true, (321049/1000000)⟩, ⟨467, true, (6233/50000)⟩, ⟨67, true, (129091/1000000)⟩, ⟨236, true, (123807/1000000)⟩, ⟨689, true, (36057/250000)⟩, ⟨123, true, (309801/1000000)⟩, ⟨38, true, (130093/1000000)⟩, ⟨25, true, (313043/1000000)⟩, ⟨59, true, (27693/200000)⟩, ⟨259, true, (301077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 3, 4, 6, 7, 11, 12, 16, 23, 36, 37, 38, 39, 42, 44, 46, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 68, 69, 70, 71, 73, 74] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 38, [3, 32, 16], ⟨78, true, (315091/1000000)⟩⟩, ⟨.polynomial 39, [5, 31, 27], ⟨234, true, (309807/1000000)⟩⟩, ⟨.polynomial 44, [26, 25, 7], ⟨389, true, (82557/250000)⟩⟩, ⟨.polynomial 45, [22, 5, 20], ⟨146, true, (15533/50000)⟩⟩, ⟨.polynomial 1, [41, 38, 12, 11, 19], ⟨28, true, (120099/1000000)⟩⟩, ⟨.polynomial 49, [39, 38, 14, 5, 19], ⟨15, true, (134587/1000000)⟩⟩, ⟨.polynomial 50, [7, 24, 0, 26, 17], ⟨59, true, (138477/1000000)⟩⟩, ⟨.polynomial 64, [2, 12, 39, 35, 21], ⟨268, true, (46699/500000)⟩⟩]
def state58 : List Endpoint := [⟨268, true, (46699/500000)⟩, ⟨59, true, (138477/1000000)⟩, ⟨15, true, (134587/1000000)⟩, ⟨28, true, (120099/1000000)⟩, ⟨146, true, (15533/50000)⟩, ⟨389, true, (82557/250000)⟩, ⟨234, true, (309807/1000000)⟩, ⟨78, true, (315091/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 12, [30, 1, 5, 43, 29, 42, 23], ⟨789, true, (76377/500000)⟩⟩, ⟨.polynomial 19, [7, 26, 40, 34, 15, 11, 21], ⟨267, true, (133803/1000000)⟩⟩, ⟨.polynomial 28, [0, 2, 26], ⟨278, true, (320201/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [24, 2, 40, 0, 47, 11, 44], ⟨17, true, (12407/100000)⟩⟩]
def state59 : List Endpoint := [⟨17, true, (12407/100000)⟩, ⟨278, true, (320201/1000000)⟩, ⟨267, true, (133803/1000000)⟩, ⟨789, true, (76377/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-192913/500000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-301077/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-12407/100000),[])]
def factor7 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-15533/50000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-315091/1000000),[])]
def factor12 : Polynomial := [(1,[5]),(-1,[3])]
def factor13 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation14
def factor14 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation15
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation15
def factor15 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (192913/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((192913/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (301077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((301077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (12407/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((12407/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (15533/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((15533/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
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
  · have he := hb (⟨78, true, (315091/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((315091/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation15.terms (by simpa [CoordinateRelation15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation15.terms) hs (by decide +kernel) hr
    unfold factor15
    norm_num [CoordinateRelation15.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(490669/1000000)), ((31/251),(92793/200000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((89223/200000),(170461/200000)), ((43301/200000),(113167/200000)), ((43301/200000),(576999/1000000)), ((109649/250000),(156699/200000)), ((163501/200000),1), ((31/251),(92793/200000)), ((31/251),(287709/500000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(490669/1000000)), ((31/251),(18559/40000)), ((535983/1000000),(220/251)), ((536009/1000000),(220/251)), ((535983/1000000),(220/251)), ((535983/1000000),(220/251)), ((110113/250000),(26643/31250)), ((105421/500000),(113227/200000)), ((16477/100000),(288581/500000)), ((219283/500000),(156699/200000)), ((163501/200000),1), ((31/251),(463991/1000000)), ((31/251),(287709/500000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(463991/1000000)⟩, ⟨1,0,false,(490669/1000000)⟩, ⟨2,1,false,(18559/40000)⟩, ⟨2,10,true,(163501/200000)⟩, ⟨3,12,false,(287709/500000)⟩, ⟨4,3,true,(536009/1000000)⟩, ⟨5,6,false,(26643/31250)⟩, ⟨6,8,true,(16477/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(490669/1000000)), ((31/251),(18559/40000)), ((535983/1000000),(220/251)), ((536009/1000000),(220/251)), ((536009/1000000),(220/251)), ((536009/1000000),(220/251)), ((89223/200000),(26643/31250)), ((43301/200000),(113167/200000)), ((43301/200000),(577027/1000000)), ((109649/250000),(156699/200000)), ((163501/200000),1), ((31/251),(463991/1000000)), ((31/251),(287709/500000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨7,7,false,(113167/200000)⟩, ⟨8,7,true,(43301/200000)⟩, ⟨9,6,true,(89223/200000)⟩, ⟨10,8,true,(43301/200000)⟩, ⟨11,9,true,(109649/250000)⟩, ⟨12,5,true,(536009/1000000)⟩, ⟨13,4,true,(536009/1000000)⟩, ⟨14,8,false,(577027/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(490669/1000000)), ((31/251),(92793/200000)), ((536009/1000000),(220/251)), ((21441/40000),(220/251)), ((21441/40000),(220/251)), ((21441/40000),(220/251)), ((89223/200000),(170461/200000)), ((43301/200000),(113167/200000)), ((43301/200000),(57701/100000)), ((109649/250000),(156699/200000)), ((163501/200000),1), ((31/251),(18559/40000)), ((31/251),(287709/500000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨15,2,true,(536009/1000000)⟩, ⟨0,11,false,(18559/40000)⟩, ⟨2,1,false,(92793/200000)⟩, ⟨4,3,true,(21441/40000)⟩, ⟨5,6,false,(170461/200000)⟩, ⟨12,5,true,(21441/40000)⟩, ⟨13,4,true,(21441/40000)⟩, ⟨14,8,false,(57701/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨15,2,true,(21441/40000)⟩, ⟨0,11,false,(92793/200000)⟩, ⟨4,3,true,(107207/200000)⟩, ⟨12,5,true,(107207/200000)⟩, ⟨13,4,true,(107207/200000)⟩, ⟨14,8,false,(576999/1000000)⟩, ⟨15,2,true,(107207/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  exact coordinate_bounds p hbox hs hstate59


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true] ++ base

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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((1074696993063/50200000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3041649050619/50200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2764980472059/50200000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((578643131/12500000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((41130683/3150050000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-851445452943/10040000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((168220426093/12550000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((16182801651/200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4717811313639/50200000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((10241/250000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-77569992483/5020000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-125675504997/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb17 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨156, false, (8615275821/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (92793/200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (54377001/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (6579854846901/10040000000000)⟩, ⟨39, false, (26438663729/31500500000)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52217895489/63001000000)⟩, ⟨24, false, (33617851022233/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3233851353099/10040000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,6) true (8615275821/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8615275821/12600200000))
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
    cap_seed hs (4,5,1) true (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((92793/200000))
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
    cap_seed hs (3,4,5) true (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((92793/200000))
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
    cap_seed hs (2,5,8) false (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10402022333/12600200000))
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
    cap_seed hs (0,1,9) false (54377001/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((54377001/125500000))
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
    cap_seed hs (0,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10402022333/12600200000))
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
    cap_seed hs (0,4,5) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (26438663729/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26438663729/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (5954434017/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((5954434017/12500000000))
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
    cap_seed hs (0,3,4) true (52217895489/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52217895489/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (33617851022233/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((33617851022233/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3233851353099/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3233851353099/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,5,1) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-107207/200000))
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (2198177667/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2198177667/12600200000))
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
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 3 0 7 8 9
def clause : Clause := [[(-1,[78, 239]), (-1,[789, 23]), (1,[89, 237]), (-1,[79, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (1,[58, 247]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 1 7 0 2 8 9
def clause : Clause := [[(-1,[28, 179]), (-1,[289, 17]), (1,[89, 127]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(-1,[258, 379]), (-1,[589, 237]), (1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 77, 70], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [89, 77, 87, 82, 23], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [84, 72, 83, 79, 18], ⟨37, true, (90247/500000)⟩⟩, ⟨.polynomial 3, [80, 72, 78, 73, 19], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [92, 69, 89, 72, 28], ⟨123, true, (56593/500000)⟩⟩, ⟨.polynomial 5, [81, 45, 80, 46, 24], ⟨589, true, (111679/1000000)⟩⟩, ⟨.polynomial 6, [62, 39, 57, 46, 9], ⟨359, true, (66101/500000)⟩⟩, ⟨.polynomial 7, [72, 35, 68, 45, 9], ⟨127, true, (100663/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (100663/1000000)⟩, ⟨359, true, (66101/500000)⟩, ⟨589, true, (111679/1000000)⟩, ⟨123, true, (56593/500000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (90247/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨578, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 36, 58, 46, 10], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [86, 68, 79, 72, 8], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 10, [86, 40, 81, 44, 25], ⟨568, true, (15687/125000)⟩⟩, ⟨.polynomial 11, [84, 5, 80, 44, 11], ⟨59, true, (108591/1000000)⟩⟩, ⟨.polynomial 12, [58, 0, 56, 89, 57, 88, 34], ⟨789, true, (27561/200000)⟩⟩, ⟨.polynomial 13, [83, 79, 0, 101, 9, 80, 26], ⟨237, true, (22877/200000)⟩⟩, ⟨.polynomial 14, [44, 101, 85, 79, 88, 78, 25], ⟨16, true, (13943/100000)⟩⟩, ⟨.polynomial 15, [95, 74, 56, 5, 93, 78, 31], ⟨247, true, (64663/500000)⟩⟩]
def state1 : List Endpoint := [⟨247, true, (64663/500000)⟩, ⟨16, true, (13943/100000)⟩, ⟨237, true, (22877/200000)⟩, ⟨789, true, (27561/200000)⟩, ⟨59, true, (108591/1000000)⟩, ⟨568, true, (15687/125000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [93, 60, 86, 9, 92, 61, 36], ⟨578, true, (151759/1000000)⟩⟩, ⟨.polynomial 17, [103, 53, 93, 81, 15, 59, 26], ⟨46, true, (121241/1000000)⟩⟩, ⟨.polynomial 18, [94, 43, 12, 90, 6, 44, 31], ⟨567, true, (6063/62500)⟩⟩, ⟨.polynomial 19, [87, 50, 84, 68, 14, 56, 25], ⟨267, true, (12311/125000)⟩⟩, ⟨.polynomial 20, [76, 47, 63, 65, 75, 52, 25], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 21, [11, 98, 84], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 22, [44, 19, 99], ⟨357, false, (603001/1000000)⟩⟩, ⟨.polynomial 23, [5, 94, 59], ⟨48, true, (307241/1000000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (307241/1000000)⟩, ⟨357, false, (603001/1000000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨479, true, (19969/200000)⟩, ⟨267, true, (12311/125000)⟩, ⟨567, true, (6063/62500)⟩, ⟨46, true, (121241/1000000)⟩, ⟨578, true, (151759/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [40, 95, 13], ⟨56, false, (657999/1000000)⟩⟩, ⟨.polynomial 25, [102, 41, 8], ⟨78, false, (78967/125000)⟩⟩, ⟨.polynomial 26, [11, 97, 56], ⟨18, true, (32543/100000)⟩⟩, ⟨.polynomial 27, [13, 85, 72], ⟨239, true, (60077/200000)⟩⟩, ⟨.polynomial 28, [8, 88, 54], ⟨278, true, (35561/125000)⟩⟩, ⟨.polynomial 29, [9, 87, 54], ⟨269, true, (35561/125000)⟩⟩, ⟨.polynomial 30, [65, 13, 58], ⟨158, true, (337759/1000000)⟩⟩, ⟨.polynomial 31, [77, 5], ⟨38, true, (26677/250000)⟩⟩]
def state3 : List Endpoint := [⟨38, true, (26677/250000)⟩, ⟨158, true, (337759/1000000)⟩, ⟨269, true, (35561/125000)⟩, ⟨278, true, (35561/125000)⟩, ⟨239, true, (60077/200000)⟩, ⟨18, true, (32543/100000)⟩, ⟨78, false, (78967/125000)⟩, ⟨56, false, (657999/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [78, 9], ⟨358, true, (22909/200000)⟩⟩, ⟨.polynomial 33, [101], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 34, [89], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [55, 80, 31, 32, 111, 2, 29], ⟨578, true, (35311/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [54, 72, 107, 18, 124, 104, 103], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [54, 16, 33, 116, 121, 101, 7], ⟨267, true, (114571/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [13, 19, 110, 115, 111, 71, 67], ⟨179, true, (14911/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [55, 3, 109, 116, 17, 37], ⟨27, true, (102903/1000000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (102903/1000000)⟩, ⟨179, true, (14911/125000)⟩, ⟨267, true, (114571/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨578, true, (35311/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (22909/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨27, true, (102903/1000000)⟩, ⟨179, true, (14911/125000)⟩, ⟨267, true, (114571/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨578, true, (35311/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (22909/200000)⟩, ⟨38, true, (26677/250000)⟩, ⟨158, true, (337759/1000000)⟩, ⟨269, true, (35561/125000)⟩, ⟨278, true, (35561/125000)⟩, ⟨239, true, (60077/200000)⟩, ⟨18, true, (32543/100000)⟩, ⟨48, true, (307241/1000000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨247, true, (64663/500000)⟩, ⟨16, true, (13943/100000)⟩, ⟨789, true, (27561/200000)⟩, ⟨59, true, (108591/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (100663/1000000)⟩, ⟨589, true, (111679/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨156, false, (8615275821/12600200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (54377001/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (26438663729/31500500000)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52217895489/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 24, 25, 27, 28, 31, 32, 34, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 61, 62, 63, 65, 66, 68, 70, 71, 73, 75, 76, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 92, 93, 94, 95, 97, 98, 100, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 116, 117, 119, 120, 122, 123, 125, 127, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [37, 4, 74, 79, 37], ⟨78, false, (30347/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [38, 5, 75, 80, 20, 74], ⟨79, true, (54101/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [39, 6, 76, 81, 44, 30, 63], ⟨347, false, (307443/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [40, 7, 77, 82, 44, 10], ⟨357, false, (492341/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [40, 50, 79, 21, 81, 38], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [41, 51, 80, 22, 86, 60, 59], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [42, 52, 81, 23, 84, 15], ⟨568, true, (12743/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,9, false⟩, [43, 53, 82, 24, 42, 30], ⟨169, false, (573073/1000000)⟩⟩]
def state5 : List Endpoint := [⟨169, false, (573073/1000000)⟩, ⟨568, true, (12743/100000)⟩, ⟨456, true, (5987/50000)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (492341/1000000)⟩, ⟨347, false, (307443/500000)⟩, ⟨79, true, (54101/500000)⟩, ⟨78, false, (30347/50000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 51, 6, 84, 89, 2, 61], ⟨457, true, (24827/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [4, 52, 7, 85, 87, 2, 31], ⟨578, true, (24727/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 54, 85, 86, 91, 1, 64], ⟨456, true, (126271/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [10, 55, 86, 87, 84, 29], ⟨689, true, (25491/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [45, 63, 33, 28, 80, 65, 60], ⟨579, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [45, 63, 80, 83, 13, 93, 87], ⟨67, true, (30151/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [46, 64, 81, 84, 83, 5, 4], ⟨567, true, (112157/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [46, 64, 36, 84, 85, 4, 67], ⟨467, true, (11801/100000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (11801/100000)⟩, ⟨567, true, (112157/1000000)⟩, ⟨67, true, (30151/250000)⟩, ⟨579, true, (22547/200000)⟩, ⟨689, true, (25491/200000)⟩, ⟨456, true, (126271/1000000)⟩, ⟨578, true, (24727/125000)⟩, ⟨457, true, (24827/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [45, 4, 26, 83, 100, 29, 93], ⟨16, true, (4211/25000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [46, 35, 83, 28, 101, 30, 94], ⟨17, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [45, 69, 38, 80, 104, 103, 102], ⟨27, true, (13021/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [16, 3, 79, 82, 105, 104, 0], ⟨26, true, (107009/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 4, 80, 83, 84, 40], ⟨136, true, (123141/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [45, 68, 6, 70, 36, 105, 1], ⟨27, true, (60773/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [14, 65, 23, 69, 28, 25, 34], ⟨237, true, (34471/200000)⟩⟩, ⟨.polynomial 35, [1, 102, 92], ⟨25, true, (153773/500000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (153773/500000)⟩, ⟨237, true, (34471/200000)⟩, ⟨27, true, (60773/500000)⟩, ⟨136, true, (123141/1000000)⟩, ⟨26, true, (107009/1000000)⟩, ⟨27, true, (13021/125000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨16, true, (4211/25000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [104, 103, 15], ⟨45, true, (62027/200000)⟩⟩, ⟨.polynomial 0, [62, 104, 15], ⟨78, false, (585679/1000000)⟩⟩, ⟨.polynomial 37, [9, 101, 72], ⟨18, true, (8861/25000)⟩⟩, ⟨.polynomial 38, [13, 102, 71], ⟨78, true, (76651/250000)⟩⟩, ⟨.polynomial 39, [31, 98, 91], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 40, [6, 95, 85], ⟨239, true, (71671/200000)⟩⟩, ⟨.polynomial 41, [99, 96, 17], ⟨259, true, (59747/200000)⟩⟩, ⟨.polynomial 42, [33, 98, 75], ⟨278, true, (300571/1000000)⟩⟩]
def state8 : List Endpoint := [⟨278, true, (300571/1000000)⟩, ⟨259, true, (59747/200000)⟩, ⟨239, true, (71671/200000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (76651/250000)⟩, ⟨18, true, (8861/25000)⟩, ⟨78, false, (585679/1000000)⟩, ⟨45, true, (62027/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨278, true, (300571/1000000)⟩, ⟨259, true, (59747/200000)⟩, ⟨239, true, (71671/200000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (76651/250000)⟩, ⟨18, true, (8861/25000)⟩, ⟨78, false, (585679/1000000)⟩, ⟨45, true, (62027/200000)⟩, ⟨25, true, (153773/500000)⟩, ⟨27, true, (60773/500000)⟩, ⟨136, true, (123141/1000000)⟩, ⟨26, true, (107009/1000000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨467, true, (11801/100000)⟩, ⟨567, true, (112157/1000000)⟩, ⟨67, true, (30151/250000)⟩, ⟨579, true, (22547/200000)⟩, ⟨689, true, (25491/200000)⟩, ⟨456, true, (126271/1000000)⟩, ⟨578, true, (24727/125000)⟩, ⟨169, false, (573073/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (492341/1000000)⟩, ⟨179, true, (14911/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (26677/250000)⟩, ⟨48, true, (307241/1000000)⟩, ⟨789, true, (27561/200000)⟩, ⟨59, true, (108591/1000000)⟩, ⟨156, false, (8615275821/12600200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (26438663729/31500500000)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52217895489/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 33, 37, 38, 40, 46, 50, 51, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [10, 61, 50], ⟨138, true, (309141/1000000)⟩⟩, ⟨.polynomial 44, [62, 61, 18], ⟨389, true, (62691/200000)⟩⟩, ⟨.polynomial 45, [57, 15, 53], ⟨146, true, (30401/100000)⟩⟩, ⟨.polynomial 46, [56, 22, 52], ⟨158, true, (47977/125000)⟩⟩, ⟨.polynomial 47, [55, 27, 51], ⟨169, true, (38161/125000)⟩⟩, ⟨.polynomial 48, [54, 28, 33], ⟨189, true, (350093/1000000)⟩⟩, ⟨.polynomial 1, [89, 82, 14, 32, 51], ⟨28, true, (55539/500000)⟩⟩, ⟨.polynomial 2, [86, 11, 33, 84, 48], ⟨37, true, (198831/1000000)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (198831/1000000)⟩, ⟨28, true, (55539/500000)⟩, ⟨189, true, (350093/1000000)⟩, ⟨169, true, (38161/125000)⟩, ⟨158, true, (47977/125000)⟩, ⟨146, true, (30401/100000)⟩, ⟨389, true, (62691/200000)⟩, ⟨138, true, (309141/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [84, 83, 37, 13, 48], ⟨15, true, (29387/250000)⟩⟩, ⟨.polynomial 3, [86, 82, 38, 13, 50], ⟨79, true, (55811/500000)⟩⟩, ⟨.polynomial 50, [17, 62, 1, 66, 34], ⟨59, true, (64991/500000)⟩⟩, ⟨.polynomial 51, [68, 63, 67, 7, 35], ⟨589, true, (72457/500000)⟩⟩, ⟨.polynomial 52, [88, 60, 86, 31, 18], ⟨568, true, (141611/1000000)⟩⟩, ⟨.polynomial 53, [62, 92, 72, 4, 12, 90, 54], ⟨137, true, (63547/500000)⟩⟩, ⟨.polynomial 12, [73, 3, 12, 91, 72, 90, 59], ⟨789, true, (14827/100000)⟩⟩, ⟨.polynomial 54, [22, 83, 72, 26, 91, 85, 57], ⟨256, true, (27447/200000)⟩⟩]
def state10 : List Endpoint := [⟨256, true, (27447/200000)⟩, ⟨789, true, (14827/100000)⟩, ⟨137, true, (63547/500000)⟩, ⟨568, true, (141611/1000000)⟩, ⟨589, true, (72457/500000)⟩, ⟨59, true, (64991/500000)⟩, ⟨79, true, (55811/500000)⟩, ⟨15, true, (29387/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [23, 16, 73, 25, 43, 85, 57], ⟨247, true, (151849/1000000)⟩⟩, ⟨.polynomial 17, [25, 71, 93, 87, 10, 35, 53], ⟨46, true, (129817/1000000)⟩⟩, ⟨.polynomial 55, [23, 34, 12, 95, 93, 37, 58], ⟨157, true, (103723/1000000)⟩⟩, ⟨.polynomial 56, [12, 42, 85, 31, 99, 68, 59], ⟨127, true, (118993/1000000)⟩⟩, ⟨.polynomial 19, [23, 71, 91, 82, 45, 33, 53], ⟨267, true, (1581/12500)⟩⟩, ⟨.polynomial 23, [3, 95, 75], ⟨48, true, (315817/1000000)⟩⟩, ⟨.polynomial 24, [63, 96, 9], ⟨56, false, (160471/250000)⟩⟩, ⟨.polynomial 25, [100, 64, 27], ⟨578, false, (476891/1000000)⟩⟩]
def state11 : List Endpoint := [⟨578, false, (476891/1000000)⟩, ⟨56, false, (160471/250000)⟩, ⟨48, true, (315817/1000000)⟩, ⟨267, true, (1581/12500)⟩, ⟨127, true, (118993/1000000)⟩, ⟨157, true, (103723/1000000)⟩, ⟨46, true, (129817/1000000)⟩, ⟨247, true, (151849/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [39, 14, 71], ⟨69, true, (162613/500000)⟩⟩, ⟨.polynomial 28, [4, 93, 73], ⟨278, true, (1953/6250)⟩⟩, ⟨.polynomial 29, [5, 93, 73], ⟨269, true, (1953/6250)⟩⟩, ⟨.polynomial 31, [86, 33], ⟨38, true, (119269/1000000)⟩⟩, ⟨.polynomial 32, [87, 50], ⟨358, true, (5789/40000)⟩⟩, ⟨.polynomial 33, [32], ⟨123, true, (75493/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [73, 88, 20, 22, 106, 1, 18], ⟨578, true, (3213/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [8, 45, 46, 108, 106, 83, 26], ⟨179, true, (123757/1000000)⟩⟩]
def state12 : List Endpoint := [⟨179, true, (123757/1000000)⟩, ⟨578, true, (3213/15625)⟩, ⟨123, true, (75493/250000)⟩, ⟨358, true, (5789/40000)⟩, ⟨38, true, (119269/1000000)⟩, ⟨269, true, (1953/6250)⟩, ⟨278, true, (1953/6250)⟩, ⟨69, true, (162613/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨179, true, (123757/1000000)⟩, ⟨578, true, (3213/15625)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (119269/1000000)⟩, ⟨269, true, (1953/6250)⟩, ⟨278, true, (1953/6250)⟩, ⟨69, true, (162613/500000)⟩, ⟨578, false, (476891/1000000)⟩, ⟨48, true, (315817/1000000)⟩, ⟨127, true, (118993/1000000)⟩, ⟨157, true, (103723/1000000)⟩, ⟨247, true, (151849/1000000)⟩, ⟨256, true, (27447/200000)⟩, ⟨789, true, (14827/100000)⟩, ⟨137, true, (63547/500000)⟩, ⟨568, true, (141611/1000000)⟩, ⟨589, true, (72457/500000)⟩, ⟨59, true, (64991/500000)⟩, ⟨146, true, (30401/100000)⟩, ⟨259, true, (59747/200000)⟩, ⟨239, true, (71671/200000)⟩, ⟨78, true, (76651/250000)⟩, ⟨18, true, (8861/25000)⟩, ⟨45, true, (62027/200000)⟩, ⟨25, true, (153773/500000)⟩, ⟨27, true, (60773/500000)⟩, ⟨67, true, (30151/250000)⟩, ⟨456, true, (126271/1000000)⟩, ⟨169, false, (573073/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (8615275821/12600200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52217895489/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 29, 33, 34, 36, 37, 39, 40, 41, 47, 50, 52, 53, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [42, 1, 21, 75, 42], ⟨78, false, (577863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [43, 2, 22, 76, 18, 72], ⟨79, true, (23821/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [44, 3, 23, 77, 47, 37, 63], ⟨347, false, (301697/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [45, 4, 24, 78, 46, 35], ⟨378, false, (210739/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [33, 50, 2, 30, 27, 31, 58], ⟨457, true, (130249/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [34, 51, 3, 31, 79, 20, 21], ⟨578, true, (110721/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 53, 78, 32, 29, 1, 61], ⟨456, true, (6697/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [6, 54, 79, 33, 81, 1], ⟨568, true, (147329/1000000)⟩⟩]
def state13 : List Endpoint := [⟨568, true, (147329/1000000)⟩, ⟨456, true, (6697/50000)⟩, ⟨578, true, (110721/500000)⟩, ⟨457, true, (130249/1000000)⟩, ⟨378, false, (210739/500000)⟩, ⟨347, false, (301697/500000)⟩, ⟨79, true, (23821/200000)⟩, ⟨78, false, (577863/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [7, 55, 80, 34, 79, 21], ⟨689, true, (135553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [50, 0, 15, 81, 89, 79, 29], ⟨236, true, (24231/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 63, 19, 21, 29, 64, 61], ⟨579, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 63, 77, 79, 36, 87, 32], ⟨67, true, (127121/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [51, 64, 78, 80, 79, 7, 6], ⟨567, true, (116347/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [51, 23, 22, 80, 81, 6, 31], ⟨467, true, (122671/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [50, 5, 18, 80, 92, 36, 87], ⟨16, true, (93103/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [12, 1, 75, 77, 95, 94, 40], ⟨26, true, (54977/500000)⟩⟩]
def state14 : List Endpoint := [⟨26, true, (54977/500000)⟩, ⟨16, true, (93103/500000)⟩, ⟨467, true, (122671/1000000)⟩, ⟨567, true, (116347/1000000)⟩, ⟨67, true, (127121/1000000)⟩, ⟨579, true, (114829/1000000)⟩, ⟨236, true, (24231/200000)⟩, ⟨689, true, (135553/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [13, 2, 76, 78, 79, 30], ⟨136, true, (126553/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 64, 76, 77, 49, 24], ⟨568, false, (92203/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [49, 68, 5, 28, 42, 96, 2], ⟨27, true, (124753/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [47, 65, 19, 69, 21, 9, 39], ⟨237, true, (2953/15625)⟩⟩, ⟨.polynomial 35, [1, 95, 87], ⟨25, true, (310753/1000000)⟩⟩, ⟨.polynomial 36, [97, 96, 16], ⟨45, true, (316249/1000000)⟩⟩, ⟨.polynomial 0, [64, 97, 16], ⟨78, false, (562053/1000000)⟩⟩, ⟨.polynomial 37, [8, 95, 72], ⟨18, true, (186103/500000)⟩⟩]
def state15 : List Endpoint := [⟨18, true, (186103/500000)⟩, ⟨78, false, (562053/1000000)⟩, ⟨45, true, (316249/1000000)⟩, ⟨25, true, (310753/1000000)⟩, ⟨237, true, (2953/15625)⟩, ⟨27, true, (124753/1000000)⟩, ⟨568, false, (92203/250000)⟩, ⟨136, true, (126553/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨18, true, (186103/500000)⟩, ⟨78, false, (562053/1000000)⟩, ⟨45, true, (316249/1000000)⟩, ⟨25, true, (310753/1000000)⟩, ⟨237, true, (2953/15625)⟩, ⟨27, true, (124753/1000000)⟩, ⟨568, false, (92203/250000)⟩, ⟨136, true, (126553/1000000)⟩, ⟨467, true, (122671/1000000)⟩, ⟨567, true, (116347/1000000)⟩, ⟨67, true, (127121/1000000)⟩, ⟨579, true, (114829/1000000)⟩, ⟨236, true, (24231/200000)⟩, ⟨689, true, (135553/1000000)⟩, ⟨568, true, (147329/1000000)⟩, ⟨456, true, (6697/50000)⟩, ⟨578, true, (110721/500000)⟩, ⟨179, true, (123757/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (119269/1000000)⟩, ⟨278, true, (1953/6250)⟩, ⟨48, true, (315817/1000000)⟩, ⟨157, true, (103723/1000000)⟩, ⟨256, true, (27447/200000)⟩, ⟨789, true, (14827/100000)⟩, ⟨59, true, (64991/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 26, 27, 29, 32, 34, 36, 37, 41, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [10, 63, 40], ⟨78, true, (313121/1000000)⟩⟩, ⟨.polynomial 39, [13, 60, 55], ⟨234, true, (61431/200000)⟩⟩, ⟨.polynomial 40, [6, 58, 51], ⟨239, true, (23437/62500)⟩⟩, ⟨.polynomial 58, [26, 60, 17], ⟨258, true, (94391/250000)⟩⟩, ⟨.polynomial 41, [62, 60, 15], ⟨259, true, (300829/1000000)⟩⟩, ⟨.polynomial 43, [12, 57, 47], ⟨138, true, (312553/1000000)⟩⟩, ⟨.polynomial 44, [58, 57, 19], ⟨389, true, (321553/1000000)⟩⟩, ⟨.polynomial 45, [53, 15, 50], ⟨146, true, (308671/1000000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (308671/1000000)⟩, ⟨389, true, (321553/1000000)⟩, ⟨138, true, (312553/1000000)⟩, ⟨259, true, (300829/1000000)⟩, ⟨258, true, (94391/250000)⟩, ⟨239, true, (23437/62500)⟩, ⟨234, true, (61431/200000)⟩, ⟨78, true, (313121/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [30, 24, 49], ⟨158, true, (83633/200000)⟩⟩, ⟨.polynomial 47, [52, 26, 48], ⟨169, true, (309757/1000000)⟩⟩, ⟨.polynomial 48, [51, 27, 34], ⟨189, true, (365027/1000000)⟩⟩, ⟨.polynomial 1, [81, 76, 14, 30, 49], ⟨28, true, (57961/500000)⟩⟩, ⟨.polynomial 49, [77, 76, 37, 12, 47], ⟨15, true, (128833/1000000)⟩⟩, ⟨.polynomial 3, [79, 75, 38, 12, 49], ⟨79, true, (120071/1000000)⟩⟩, ⟨.polynomial 50, [16, 58, 1, 61, 40], ⟨59, true, (13527/100000)⟩⟩, ⟨.polynomial 51, [63, 59, 62, 6, 41], ⟨589, true, (77677/500000)⟩⟩]
def state17 : List Endpoint := [⟨589, true, (77677/500000)⟩, ⟨59, true, (13527/100000)⟩, ⟨79, true, (120071/1000000)⟩, ⟨15, true, (128833/1000000)⟩, ⟨28, true, (57961/500000)⟩, ⟨189, true, (365027/1000000)⟩, ⟨169, true, (309757/1000000)⟩, ⟨158, true, (83633/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [81, 56, 79, 32, 17], ⟨568, true, (151473/1000000)⟩⟩, ⟨.polynomial 59, [80, 41, 79, 57, 18], ⟨689, true, (69683/500000)⟩⟩, ⟨.polynomial 53, [59, 86, 68, 5, 12, 84, 54], ⟨137, true, (16381/125000)⟩⟩, ⟨.polynomial 12, [69, 4, 12, 85, 68, 84, 57], ⟨789, true, (150813/1000000)⟩⟩, ⟨.polynomial 15, [22, 40, 68, 25, 41, 78, 56], ⟨247, true, (39873/250000)⟩⟩, ⟨.polynomial 60, [21, 77, 10, 26, 85, 41, 56], ⟨127, true, (124603/1000000)⟩⟩, ⟨.polynomial 61, [18, 71, 6, 26, 17, 72, 52], ⟨357, true, (169317/1000000)⟩⟩, ⟨.polynomial 17, [26, 68, 88, 82, 11, 38, 54], ⟨46, true, (32999/250000)⟩⟩]
def state18 : List Endpoint := [⟨46, true, (32999/250000)⟩, ⟨357, true, (169317/1000000)⟩, ⟨127, true, (124603/1000000)⟩, ⟨247, true, (39873/250000)⟩, ⟨789, true, (150813/1000000)⟩, ⟨137, true, (16381/125000)⟩, ⟨689, true, (69683/500000)⟩, ⟨568, true, (151473/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 55, [24, 35, 13, 90, 88, 40, 59], ⟨157, true, (110989/1000000)⟩⟩, ⟨.polynomial 19, [23, 68, 85, 78, 43, 33, 54], ⟨267, true, (131729/1000000)⟩⟩, ⟨.polynomial 62, [29, 66, 84, 89, 92, 83, 32], ⟨27, true, (125261/1000000)⟩⟩, ⟨.polynomial 21, [0, 93, 85], ⟨25, true, (311261/1000000)⟩⟩, ⟨.polynomial 23, [4, 91, 73], ⟨48, true, (79499/250000)⟩⟩, ⟨.polynomial 24, [65, 92, 12], ⟨56, false, (316011/500000)⟩⟩, ⟨.polynomial 25, [96, 66, 29], ⟨578, false, (235187/500000)⟩⟩, ⟨.polynomial 57, [41, 17, 70], ⟨69, true, (10631/31250)⟩⟩]
def state19 : List Endpoint := [⟨69, true, (10631/31250)⟩, ⟨578, false, (235187/500000)⟩, ⟨56, false, (316011/500000)⟩, ⟨48, true, (79499/250000)⟩, ⟨25, true, (311261/1000000)⟩, ⟨27, true, (125261/1000000)⟩, ⟨267, true, (131729/1000000)⟩, ⟨157, true, (110989/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 63, [95, 67, 14], ⟨69, false, (644129/1000000)⟩⟩, ⟨.polynomial 28, [7, 90, 73], ⟨278, true, (317729/1000000)⟩⟩, ⟨.polynomial 29, [8, 90, 73], ⟨269, true, (317729/1000000)⟩⟩, ⟨.polynomial 31, [85, 36], ⟨38, true, (7857/62500)⟩⟩, ⟨.polynomial 33, [34], ⟨123, true, (61431/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 46, 47, 103, 101, 81, 27], ⟨179, true, (24979/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [74, 54, 37, 104, 23, 100], ⟨79, true, (3049/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [75, 55, 38, 105, 76, 66], ⟨378, false, (210693/500000)⟩⟩]
def state20 : List Endpoint := [⟨378, false, (210693/500000)⟩, ⟨79, true, (3049/25000)⟩, ⟨179, true, (24979/200000)⟩, ⟨123, true, (61431/200000)⟩, ⟨38, true, (7857/62500)⟩, ⟨269, true, (317729/1000000)⟩, ⟨278, true, (317729/1000000)⟩, ⟨69, false, (644129/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨378, false, (210693/500000)⟩, ⟨79, true, (3049/25000)⟩, ⟨179, true, (24979/200000)⟩, ⟨123, true, (61431/200000)⟩, ⟨38, true, (7857/62500)⟩, ⟨269, true, (317729/1000000)⟩, ⟨278, true, (317729/1000000)⟩, ⟨69, false, (644129/1000000)⟩, ⟨69, true, (10631/31250)⟩, ⟨578, false, (235187/500000)⟩, ⟨48, true, (79499/250000)⟩, ⟨25, true, (311261/1000000)⟩, ⟨27, true, (125261/1000000)⟩, ⟨157, true, (110989/1000000)⟩, ⟨357, true, (169317/1000000)⟩, ⟨127, true, (124603/1000000)⟩, ⟨247, true, (39873/250000)⟩, ⟨789, true, (150813/1000000)⟩, ⟨137, true, (16381/125000)⟩, ⟨568, true, (151473/1000000)⟩, ⟨589, true, (77677/500000)⟩, ⟨59, true, (13527/100000)⟩, ⟨146, true, (308671/1000000)⟩, ⟨259, true, (300829/1000000)⟩, ⟨239, true, (23437/62500)⟩, ⟨78, true, (313121/1000000)⟩, ⟨18, true, (186103/500000)⟩, ⟨78, false, (562053/1000000)⟩, ⟨45, true, (316249/1000000)⟩, ⟨67, true, (127121/1000000)⟩, ⟨456, true, (6697/50000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 20, 21, 23, 24, 25, 32, 35, 37, 39, 40, 41, 42, 50, 55, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 44, 1, 29, 28, 30, 52], ⟨457, true, (16623/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 45, 2, 30, 71, 20, 21], ⟨578, true, (230569/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [29, 47, 70, 31, 30, 1, 55], ⟨456, true, (27311/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [30, 48, 71, 32, 70, 20], ⟨689, true, (69893/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [44, 0, 12, 72, 78, 70, 28], ⟨236, true, (3073/25000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [45, 22, 6, 30, 79, 71, 29], ⟨237, true, (193739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [45, 57, 21, 22, 29, 58, 55], ⟨579, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [45, 57, 69, 71, 19, 79, 32], ⟨67, true, (128563/1000000)⟩⟩]
def state21 : List Endpoint := [⟨67, true, (128563/1000000)⟩, ⟨579, true, (115051/1000000)⟩, ⟨237, true, (193739/1000000)⟩, ⟨236, true, (3073/25000)⟩, ⟨689, true, (69893/500000)⟩, ⟨456, true, (27311/200000)⟩, ⟨578, true, (230569/1000000)⟩, ⟨457, true, (16623/125000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [46, 58, 70, 72, 71, 7, 6], ⟨567, true, (118019/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [46, 22, 24, 72, 73, 6, 31], ⟨467, true, (123869/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [45, 6, 15, 72, 83, 36, 79], ⟨16, true, (48553/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [44, 24, 29, 25, 85, 22, 84], ⟨27, true, (125633/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 57, 69, 70, 44, 21], ⟨568, false, (91287/250000)⟩⟩, ⟨.polynomial 35, [1, 84, 76], ⟨25, true, (311633/1000000)⟩⟩, ⟨.polynomial 36, [86, 85, 13], ⟨45, true, (39873/125000)⟩⟩, ⟨.polynomial 0, [56, 86, 13], ⟨78, false, (276463/500000)⟩⟩]
def state22 : List Endpoint := [⟨78, false, (276463/500000)⟩, ⟨45, true, (39873/125000)⟩, ⟨25, true, (311633/1000000)⟩, ⟨568, false, (91287/250000)⟩, ⟨27, true, (125633/1000000)⟩, ⟨16, true, (48553/250000)⟩, ⟨467, true, (123869/1000000)⟩, ⟨567, true, (118019/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [5, 84, 63], ⟨18, true, (95053/250000)⟩⟩, ⟨.polynomial 38, [9, 85, 62], ⟨78, true, (314563/1000000)⟩⟩, ⟨.polynomial 39, [13, 82, 77], ⟨234, true, (7723/25000)⟩⟩, ⟨.polynomial 40, [13, 80, 73], ⟨239, true, (379739/1000000)⟩⟩, ⟨.polynomial 41, [83, 81, 13], ⟨259, true, (301051/1000000)⟩⟩, ⟨.polynomial 44, [78, 77, 17], ⟨389, true, (162893/500000)⟩⟩, ⟨.polynomial 45, [73, 12, 70], ⟨146, true, (309869/1000000)⟩⟩, ⟨.polynomial 46, [36, 21, 69], ⟨158, true, (217279/500000)⟩⟩]
def state23 : List Endpoint := [⟨158, true, (217279/500000)⟩, ⟨146, true, (309869/1000000)⟩, ⟨389, true, (162893/500000)⟩, ⟨259, true, (301051/1000000)⟩, ⟨239, true, (379739/1000000)⟩, ⟨234, true, (7723/25000)⟩, ⟨78, true, (314563/1000000)⟩, ⟨18, true, (95053/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [72, 26, 68], ⟨169, true, (62179/200000)⟩⟩, ⟨.polynomial 48, [71, 27, 42], ⟨189, true, (92177/250000)⟩⟩, ⟨.polynomial 1, [100, 96, 12, 30, 69], ⟨28, true, (29583/250000)⟩⟩, ⟨.polynomial 49, [97, 96, 48, 10, 67], ⟨15, true, (66157/500000)⟩⟩, ⟨.polynomial 3, [99, 95, 49, 10, 69], ⟨79, true, (122183/1000000)⟩⟩, ⟨.polynomial 50, [14, 78, 1, 81, 60], ⟨59, true, (137159/1000000)⟩⟩, ⟨.polynomial 51, [83, 79, 82, 6, 61], ⟨589, true, (10021/62500)⟩⟩, ⟨.polynomial 52, [101, 76, 99, 29, 15], ⟨568, true, (38877/250000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (38877/250000)⟩, ⟨589, true, (10021/62500)⟩, ⟨59, true, (137159/1000000)⟩, ⟨79, true, (122183/1000000)⟩, ⟨15, true, (66157/500000)⟩, ⟨28, true, (29583/250000)⟩, ⟨189, true, (92177/250000)⟩, ⟨169, true, (62179/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨568, true, (38877/250000)⟩, ⟨589, true, (10021/62500)⟩, ⟨59, true, (137159/1000000)⟩, ⟨79, true, (122183/1000000)⟩, ⟨28, true, (29583/250000)⟩, ⟨189, true, (92177/250000)⟩, ⟨169, true, (62179/200000)⟩, ⟨146, true, (309869/1000000)⟩, ⟨389, true, (162893/500000)⟩, ⟨259, true, (301051/1000000)⟩, ⟨239, true, (379739/1000000)⟩, ⟨234, true, (7723/25000)⟩, ⟨78, true, (314563/1000000)⟩, ⟨18, true, (95053/250000)⟩, ⟨78, false, (276463/500000)⟩, ⟨45, true, (39873/125000)⟩, ⟨25, true, (311633/1000000)⟩, ⟨568, false, (91287/250000)⟩, ⟨27, true, (125633/1000000)⟩, ⟨467, true, (123869/1000000)⟩, ⟨567, true, (118019/1000000)⟩, ⟨67, true, (128563/1000000)⟩, ⟨579, true, (115051/1000000)⟩, ⟨456, true, (27311/200000)⟩, ⟨578, true, (230569/1000000)⟩, ⟨123, true, (61431/200000)⟩, ⟨278, true, (317729/1000000)⟩, ⟨48, true, (79499/250000)⟩, ⟨789, true, (150813/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 29, 30, 35, 38, 42, 49, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 59, [65, 28, 64, 42, 14], ⟨689, true, (71047/500000)⟩⟩, ⟨.polynomial 12, [53, 3, 9, 69, 52, 68, 41], ⟨789, true, (151863/1000000)⟩⟩, ⟨.polynomial 15, [17, 28, 52, 20, 29, 62, 40], ⟨247, true, (81351/500000)⟩⟩, ⟨.polynomial 60, [16, 61, 8, 21, 69, 29, 40], ⟨127, true, (126903/1000000)⟩⟩, ⟨.polynomial 17, [20, 51, 71, 65, 8, 27, 37], ⟨46, true, (132861/1000000)⟩⟩, ⟨.polynomial 55, [18, 27, 10, 73, 71, 29, 42], ⟨157, true, (113493/1000000)⟩⟩, ⟨.polynomial 19, [17, 51, 68, 61, 31, 25, 37], ⟨267, true, (133061/1000000)⟩⟩, ⟨.polynomial 62, [23, 49, 67, 72, 75, 66, 24], ⟨27, true, (63371/500000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (63371/500000)⟩, ⟨267, true, (133061/1000000)⟩, ⟨157, true, (113493/1000000)⟩, ⟨46, true, (132861/1000000)⟩, ⟨127, true, (126903/1000000)⟩, ⟨247, true, (81351/500000)⟩, ⟨789, true, (151863/1000000)⟩, ⟨689, true, (71047/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [0, 76, 68], ⟨25, true, (156371/500000)⟩⟩, ⟨.polynomial 23, [4, 74, 56], ⟨48, true, (318861/1000000)⟩⟩, ⟨.polynomial 24, [48, 75, 10], ⟨56, false, (627987/1000000)⟩⟩, ⟨.polynomial 25, [79, 49, 23], ⟨578, false, (117233/250000)⟩⟩, ⟨.polynomial 57, [33, 15, 53], ⟨69, true, (171873/500000)⟩⟩, ⟨.polynomial 63, [78, 50, 12], ⟨69, false, (641401/1000000)⟩⟩, ⟨.polynomial 28, [7, 73, 56], ⟨278, true, (319061/1000000)⟩⟩, ⟨.polynomial 29, [8, 73, 56], ⟨269, true, (319061/1000000)⟩⟩]
def state26 : List Endpoint := [⟨269, true, (319061/1000000)⟩, ⟨278, true, (319061/1000000)⟩, ⟨69, false, (641401/1000000)⟩, ⟨69, true, (171873/500000)⟩, ⟨578, false, (117233/250000)⟩, ⟨56, false, (627987/1000000)⟩, ⟨48, true, (318861/1000000)⟩, ⟨25, true, (156371/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [68, 30], ⟨38, true, (64101/500000)⟩⟩, ⟨.polynomial 33, [28], ⟨123, true, (7723/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 38, 39, 86, 84, 64, 24], ⟨179, true, (31317/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [57, 43, 31, 87, 21, 83], ⟨79, true, (122861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [58, 44, 32, 88, 59, 50], ⟨378, false, (84273/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 62, 1, 42, 36, 44, 70], ⟨457, true, (134109/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 63, 2, 43, 89, 22, 23], ⟨578, true, (117277/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [37, 65, 88, 44, 38, 1, 73], ⟨456, true, (34481/250000)⟩⟩]
def state27 : List Endpoint := [⟨456, true, (34481/250000)⟩, ⟨578, true, (117277/500000)⟩, ⟨457, true, (134109/1000000)⟩, ⟨378, false, (84273/200000)⟩, ⟨79, true, (122861/1000000)⟩, ⟨179, true, (31317/250000)⟩, ⟨123, true, (7723/25000)⟩, ⟨38, true, (64101/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [38, 66, 89, 45, 88, 22], ⟨689, true, (14227/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 0, 12, 90, 96, 88, 35], ⟨236, true, (3857/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [63, 24, 6, 38, 97, 89, 36], ⟨237, true, (195907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 75, 23, 24, 36, 76, 73], ⟨579, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [63, 75, 87, 89, 20, 97, 40], ⟨67, true, (5159/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [64, 76, 88, 90, 89, 7, 6], ⟨567, true, (118739/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [64, 24, 26, 90, 91, 6, 37], ⟨467, true, (7771/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [63, 6, 15, 90, 101, 44, 97], ⟨16, true, (3951/20000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (3951/20000)⟩, ⟨467, true, (7771/62500)⟩, ⟨567, true, (118739/1000000)⟩, ⟨67, true, (5159/40000)⟩, ⟨579, true, (4603/40000)⟩, ⟨237, true, (195907/1000000)⟩, ⟨236, true, (3857/31250)⟩, ⟨689, true, (14227/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨16, true, (3951/20000)⟩, ⟨467, true, (7771/62500)⟩, ⟨567, true, (118739/1000000)⟩, ⟨67, true, (5159/40000)⟩, ⟨579, true, (4603/40000)⟩, ⟨237, true, (195907/1000000)⟩, ⟨236, true, (3857/31250)⟩, ⟨689, true, (14227/100000)⟩, ⟨456, true, (34481/250000)⟩, ⟨578, true, (117277/500000)⟩, ⟨457, true, (134109/1000000)⟩, ⟨378, false, (84273/200000)⟩, ⟨179, true, (31317/250000)⟩, ⟨123, true, (7723/25000)⟩, ⟨38, true, (64101/500000)⟩, ⟨278, true, (319061/1000000)⟩, ⟨578, false, (117233/250000)⟩, ⟨48, true, (318861/1000000)⟩, ⟨25, true, (156371/500000)⟩, ⟨27, true, (63371/500000)⟩, ⟨157, true, (113493/1000000)⟩, ⟨789, true, (151863/1000000)⟩, ⟨59, true, (137159/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 20, 22, 23, 24, 26, 30, 34, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [11, 35, 47, 48, 24, 16], ⟨568, false, (182169/500000)⟩⟩, ⟨.polynomial 36, [62, 61, 11], ⟨45, true, (320109/1000000)⟩⟩, ⟨.polynomial 0, [33, 62, 11], ⟨78, false, (548941/1000000)⟩⟩, ⟨.polynomial 37, [3, 60, 40], ⟨18, true, (7671/20000)⟩⟩, ⟨.polynomial 38, [7, 61, 39], ⟨78, true, (12599/40000)⟩⟩, ⟨.polynomial 39, [11, 58, 54], ⟨234, true, (19339/62500)⟩⟩, ⟨.polynomial 40, [11, 57, 50], ⟨239, true, (381907/1000000)⟩⟩, ⟨.polynomial 41, [59, 58, 11], ⟨259, true, (12043/40000)⟩⟩]
def state29 : List Endpoint := [⟨259, true, (12043/40000)⟩, ⟨239, true, (381907/1000000)⟩, ⟨234, true, (19339/62500)⟩, ⟨78, true, (12599/40000)⟩, ⟨18, true, (7671/20000)⟩, ⟨78, false, (548941/1000000)⟩, ⟨45, true, (320109/1000000)⟩, ⟨568, false, (182169/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [55, 54, 15], ⟨389, true, (32827/100000)⟩⟩, ⟨.polynomial 45, [50, 10, 47], ⟨146, true, (4849/15625)⟩⟩, ⟨.polynomial 46, [30, 19, 46], ⟨158, true, (441047/1000000)⟩⟩, ⟨.polynomial 47, [49, 23, 45], ⟨169, true, (77817/250000)⟩⟩, ⟨.polynomial 48, [48, 24, 33], ⟨189, true, (370131/1000000)⟩⟩, ⟨.polynomial 1, [76, 72, 31, 27, 46], ⟨28, true, (5969/50000)⟩⟩, ⟨.polynomial 49, [73, 72, 36, 10, 44], ⟨15, true, (16707/125000)⟩⟩, ⟨.polynomial 3, [75, 71, 37, 10, 46], ⟨79, true, (4917/40000)⟩⟩]
def state30 : List Endpoint := [⟨79, true, (4917/40000)⟩, ⟨15, true, (16707/125000)⟩, ⟨28, true, (5969/50000)⟩, ⟨189, true, (370131/1000000)⟩, ⟨169, true, (77817/250000)⟩, ⟨158, true, (441047/1000000)⟩, ⟨146, true, (4849/15625)⟩, ⟨389, true, (32827/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 50, [14, 55, 1, 58, 39], ⟨59, true, (34477/250000)⟩⟩, ⟨.polynomial 51, [60, 56, 59, 6, 40], ⟨589, true, (40577/250000)⟩⟩, ⟨.polynomial 64, [4, 25, 75, 68, 48], ⟨268, true, (93013/1000000)⟩⟩, ⟨.polynomial 52, [78, 54, 76, 28, 16], ⟨568, true, (2458/15625)⟩⟩, ⟨.polynomial 59, [77, 41, 76, 55, 17], ⟨689, true, (143303/1000000)⟩⟩, ⟨.polynomial 12, [66, 4, 12, 81, 65, 80, 54], ⟨789, true, (30473/200000)⟩⟩, ⟨.polynomial 15, [20, 37, 65, 41, 39, 74, 53], ⟨247, true, (81903/500000)⟩⟩, ⟨.polynomial 60, [19, 74, 10, 42, 81, 38, 53], ⟨127, true, (128071/1000000)⟩⟩]
def state31 : List Endpoint := [⟨127, true, (128071/1000000)⟩, ⟨247, true, (81903/500000)⟩, ⟨789, true, (30473/200000)⟩, ⟨689, true, (143303/1000000)⟩, ⟨568, true, (2458/15625)⟩, ⟨268, true, (93013/1000000)⟩, ⟨589, true, (40577/250000)⟩, ⟨59, true, (34477/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 55, [20, 28, 11, 84, 82, 33, 54], ⟨157, true, (28629/250000)⟩⟩, ⟨.polynomial 19, [19, 63, 79, 73, 38, 26, 50], ⟨267, true, (133529/1000000)⟩⟩, ⟨.polynomial 62, [44, 61, 78, 83, 86, 7, 25], ⟨27, true, (12731/100000)⟩⟩, ⟨.polynomial 21, [0, 87, 79], ⟨25, true, (31331/100000)⟩⟩, ⟨.polynomial 24, [59, 85, 8], ⟨56, false, (626183/1000000)⟩⟩, ⟨.polynomial 25, [89, 60, 24], ⟨578, false, (11713/25000)⟩⟩, ⟨.polynomial 57, [33, 14, 64], ⟨69, true, (3449/10000)⟩⟩, ⟨.polynomial 63, [88, 61, 10], ⟨69, false, (10003/15625)⟩⟩]
def state32 : List Endpoint := [⟨69, false, (10003/15625)⟩, ⟨69, true, (3449/10000)⟩, ⟨578, false, (11713/25000)⟩, ⟨56, false, (626183/1000000)⟩, ⟨25, true, (31331/100000)⟩, ⟨27, true, (12731/100000)⟩, ⟨267, true, (133529/1000000)⟩, ⟨157, true, (28629/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 29, [6, 83, 66], ⟨269, true, (319529/1000000)⟩⟩, ⟨.polynomial 31, [78, 30], ⟨38, true, (16161/125000)⟩⟩, ⟨.polynomial 33, [28], ⟨123, true, (19339/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [6, 37, 38, 95, 93, 74, 23], ⟨179, true, (15677/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [67, 45, 31, 96, 19, 92], ⟨79, true, (61597/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [68, 46, 32, 97, 69, 61], ⟨378, false, (421359/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 72, 1, 41, 36, 46, 80], ⟨457, true, (33659/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 73, 2, 42, 98, 19, 21], ⟨578, true, (118141/500000)⟩⟩]
def state33 : List Endpoint := [⟨578, true, (118141/500000)⟩, ⟨457, true, (33659/250000)⟩, ⟨378, false, (421359/1000000)⟩, ⟨79, true, (61597/500000)⟩, ⟨179, true, (15677/125000)⟩, ⟨123, true, (19339/62500)⟩, ⟨38, true, (16161/125000)⟩, ⟨269, true, (319529/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨578, true, (118141/500000)⟩, ⟨457, true, (33659/250000)⟩, ⟨378, false, (421359/1000000)⟩, ⟨79, true, (61597/500000)⟩, ⟨179, true, (15677/125000)⟩, ⟨123, true, (19339/62500)⟩, ⟨38, true, (16161/125000)⟩, ⟨269, true, (319529/1000000)⟩, ⟨69, true, (3449/10000)⟩, ⟨578, false, (11713/25000)⟩, ⟨25, true, (31331/100000)⟩, ⟨27, true, (12731/100000)⟩, ⟨267, true, (133529/1000000)⟩, ⟨157, true, (28629/250000)⟩, ⟨127, true, (128071/1000000)⟩, ⟨247, true, (81903/500000)⟩, ⟨789, true, (30473/200000)⟩, ⟨59, true, (34477/250000)⟩, ⟨28, true, (5969/50000)⟩, ⟨146, true, (4849/15625)⟩, ⟨259, true, (12043/40000)⟩, ⟨239, true, (381907/1000000)⟩, ⟨78, true, (12599/40000)⟩, ⟨18, true, (7671/20000)⟩, ⟨78, false, (548941/1000000)⟩, ⟨45, true, (320109/1000000)⟩, ⟨67, true, (5159/40000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 23, 26, 30, 32, 33, 35, 36, 37, 38, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [24, 39, 61, 26, 25, 1, 47], ⟨456, true, (13853/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [25, 40, 62, 27, 61, 17], ⟨689, true, (35847/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [36, 0, 10, 63, 69, 61, 23], ⟨236, true, (61827/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [37, 1, 11, 64, 21, 57], ⟨268, true, (46583/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [38, 20, 7, 26, 71, 63, 25], ⟨237, true, (9841/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [38, 50, 19, 20, 25, 51, 48], ⟨579, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [38, 50, 2, 63, 17, 71, 28], ⟨67, true, (129113/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [39, 51, 3, 64, 63, 8, 7], ⟨567, true, (119067/1000000)⟩⟩]
def state34 : List Endpoint := [⟨567, true, (119067/1000000)⟩, ⟨67, true, (129113/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨237, true, (9841/50000)⟩, ⟨268, true, (46583/500000)⟩, ⟨236, true, (61827/500000)⟩, ⟨689, true, (35847/250000)⟩, ⟨456, true, (13853/100000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 21, 22, 64, 65, 7, 27], ⟨467, true, (62273/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [39, 7, 16, 5, 75, 32, 71], ⟨16, true, (198921/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 49, 61, 62, 38, 19], ⟨568, false, (182053/500000)⟩⟩, ⟨.polynomial 36, [76, 75, 12], ⟨45, true, (80159/250000)⟩⟩, ⟨.polynomial 0, [47, 76, 12], ⟨78, false, (547213/1000000)⟩⟩, ⟨.polynomial 37, [3, 74, 54], ⟨18, true, (384921/1000000)⟩⟩, ⟨.polynomial 38, [7, 75, 53], ⟨78, true, (315113/1000000)⟩⟩, ⟨.polynomial 39, [12, 72, 68], ⟨234, true, (154827/500000)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (154827/500000)⟩, ⟨78, true, (315113/1000000)⟩, ⟨18, true, (384921/1000000)⟩, ⟨78, false, (547213/1000000)⟩, ⟨45, true, (80159/250000)⟩, ⟨568, false, (182053/500000)⟩, ⟨16, true, (198921/1000000)⟩, ⟨467, true, (62273/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 40, [11, 71, 64], ⟨239, true, (19141/50000)⟩⟩, ⟨.polynomial 42, [29, 13, 56], ⟨278, true, (63939/200000)⟩⟩, ⟨.polynomial 44, [69, 68, 16], ⟨389, true, (82347/250000)⟩⟩, ⟨.polynomial 45, [64, 10, 61], ⟨146, true, (155273/500000)⟩⟩, ⟨.polynomial 46, [33, 20, 60], ⟨158, true, (221899/500000)⟩⟩, ⟨.polynomial 47, [63, 25, 59], ⟨169, true, (38927/125000)⟩⟩, ⟨.polynomial 48, [62, 26, 38], ⟨189, true, (370781/1000000)⟩⟩, ⟨.polynomial 1, [90, 86, 33, 29, 60], ⟨28, true, (119851/1000000)⟩⟩]
def state36 : List Endpoint := [⟨28, true, (119851/1000000)⟩, ⟨189, true, (370781/1000000)⟩, ⟨169, true, (38927/125000)⟩, ⟨158, true, (221899/500000)⟩, ⟨146, true, (155273/500000)⟩, ⟨389, true, (82347/250000)⟩, ⟨278, true, (63939/200000)⟩, ⟨239, true, (19141/50000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [87, 86, 41, 10, 58], ⟨15, true, (671/5000)⟩⟩, ⟨.polynomial 3, [89, 85, 42, 10, 60], ⟨79, true, (7701/62500)⟩⟩, ⟨.polynomial 50, [14, 69, 1, 72, 53], ⟨59, true, (69117/500000)⟩⟩, ⟨.polynomial 51, [74, 70, 73, 6, 54], ⟨589, true, (20393/125000)⟩⟩, ⟨.polynomial 64, [4, 26, 89, 82, 62], ⟨268, true, (93243/1000000)⟩⟩, ⟨.polynomial 52, [92, 68, 90, 29, 16], ⟨568, true, (158103/1000000)⟩⟩, ⟨.polynomial 59, [91, 46, 90, 69, 17], ⟨689, true, (143841/1000000)⟩⟩, ⟨.polynomial 12, [80, 4, 12, 95, 79, 94, 68], ⟨789, true, (152587/1000000)⟩⟩]
def state37 : List Endpoint := [⟨789, true, (152587/1000000)⟩, ⟨689, true, (143841/1000000)⟩, ⟨568, true, (158103/1000000)⟩, ⟨268, true, (93243/1000000)⟩, ⟨589, true, (20393/125000)⟩, ⟨59, true, (69117/500000)⟩, ⟨79, true, (7701/62500)⟩, ⟨15, true, (671/5000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨789, true, (152587/1000000)⟩, ⟨689, true, (143841/1000000)⟩, ⟨568, true, (158103/1000000)⟩, ⟨268, true, (93243/1000000)⟩, ⟨589, true, (20393/125000)⟩, ⟨59, true, (69117/500000)⟩, ⟨79, true, (7701/62500)⟩, ⟨28, true, (119851/1000000)⟩, ⟨189, true, (370781/1000000)⟩, ⟨169, true, (38927/125000)⟩, ⟨146, true, (155273/500000)⟩, ⟨278, true, (63939/200000)⟩, ⟨239, true, (19141/50000)⟩, ⟨234, true, (154827/500000)⟩, ⟨78, true, (315113/1000000)⟩, ⟨18, true, (384921/1000000)⟩, ⟨78, false, (547213/1000000)⟩, ⟨45, true, (80159/250000)⟩, ⟨568, false, (182053/500000)⟩, ⟨467, true, (62273/500000)⟩, ⟨567, true, (119067/1000000)⟩, ⟨67, true, (129113/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨456, true, (13853/100000)⟩, ⟨578, true, (118141/500000)⟩, ⟨123, true, (19339/62500)⟩, ⟨25, true, (31331/100000)⟩, ⟨27, true, (12731/100000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 31, 32, 37, 42, 43, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [15, 55, 8, 27, 62, 11, 34], ⟨127, true, (64309/500000)⟩⟩, ⟨.polynomial 55, [16, 23, 9, 65, 63, 25, 35], ⟨157, true, (114949/1000000)⟩⟩, ⟨.polynomial 19, [15, 44, 60, 54, 27, 21, 32], ⟨267, true, (133699/1000000)⟩⟩, ⟨.polynomial 62, [29, 42, 59, 64, 67, 6, 21], ⟨27, true, (25519/200000)⟩⟩, ⟨.polynomial 21, [0, 68, 60], ⟨25, true, (62719/200000)⟩⟩, ⟨.polynomial 24, [40, 66, 7], ⟨56, false, (39087/62500)⟩⟩, ⟨.polynomial 25, [70, 41, 20], ⟨578, false, (234191/500000)⟩⟩, ⟨.polynomial 57, [28, 13, 45], ⟨69, true, (345329/1000000)⟩⟩]
def state38 : List Endpoint := [⟨69, true, (345329/1000000)⟩, ⟨578, false, (234191/500000)⟩, ⟨56, false, (39087/62500)⟩, ⟨25, true, (62719/200000)⟩, ⟨27, true, (25519/200000)⟩, ⟨267, true, (133699/1000000)⟩, ⟨157, true, (114949/1000000)⟩, ⟨127, true, (64309/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 63, [69, 42, 9], ⟨69, false, (319827/500000)⟩⟩, ⟨.polynomial 29, [6, 64, 47], ⟨269, true, (319699/1000000)⟩⟩, ⟨.polynomial 31, [59, 26], ⟨38, true, (811/6250)⟩⟩, ⟨.polynomial 33, [24], ⟨123, true, (154827/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [6, 32, 33, 76, 74, 55, 21], ⟨179, true, (125479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [48, 37, 27, 77, 18, 73], ⟨79, true, (123333/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [49, 38, 28, 78, 50, 43], ⟨378, false, (210679/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 53, 1, 36, 32, 38, 61], ⟨457, true, (67437/500000)⟩⟩]
def state39 : List Endpoint := [⟨457, true, (67437/500000)⟩, ⟨378, false, (210679/500000)⟩, ⟨79, true, (123333/1000000)⟩, ⟨179, true, (125479/1000000)⟩, ⟨123, true, (154827/500000)⟩, ⟨38, true, (811/6250)⟩, ⟨269, true, (319699/1000000)⟩, ⟨69, false, (319827/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 54, 2, 37, 79, 18, 20], ⟨578, true, (47407/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [33, 56, 78, 38, 34, 1, 64], ⟨456, true, (138803/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [34, 57, 79, 39, 78, 18], ⟨689, true, (143879/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [53, 0, 11, 80, 54, 24], ⟨56, false, (156237/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [54, 1, 12, 81, 87, 79, 32], ⟨236, true, (123751/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [55, 2, 13, 82, 28, 75], ⟨268, true, (9331/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [56, 22, 8, 36, 89, 81, 34], ⟨237, true, (98597/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [56, 67, 1, 80, 19, 88, 37], ⟨67, true, (129173/1000000)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (129173/1000000)⟩, ⟨237, true, (98597/500000)⟩, ⟨268, true, (9331/100000)⟩, ⟨236, true, (123751/1000000)⟩, ⟨56, false, (156237/250000)⟩, ⟨689, true, (143879/1000000)⟩, ⟨456, true, (138803/1000000)⟩, ⟨578, true, (47407/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [57, 68, 2, 81, 80, 8, 7], ⟨567, true, (7451/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 23, 24, 81, 82, 7, 35], ⟨467, true, (124643/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [57, 7, 16, 4, 92, 41, 88], ⟨16, true, (199477/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 66, 78, 79, 56, 20], ⟨568, false, (364029/1000000)⟩⟩, ⟨.polynomial 36, [93, 92, 12], ⟨45, true, (160437/500000)⟩⟩, ⟨.polynomial 0, [64, 93, 12], ⟨78, false, (27323/50000)⟩⟩, ⟨.polynomial 37, [3, 91, 71], ⟨18, true, (385477/1000000)⟩⟩, ⟨.polynomial 38, [7, 92, 70], ⟨78, true, (315173/1000000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (315173/1000000)⟩, ⟨18, true, (385477/1000000)⟩, ⟨78, false, (27323/50000)⟩, ⟨45, true, (160437/500000)⟩, ⟨568, false, (364029/1000000)⟩, ⟨16, true, (199477/1000000)⟩, ⟨467, true, (124643/1000000)⟩, ⟨567, true, (7451/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨78, true, (315173/1000000)⟩, ⟨18, true, (385477/1000000)⟩, ⟨78, false, (27323/50000)⟩, ⟨45, true, (160437/500000)⟩, ⟨568, false, (364029/1000000)⟩, ⟨467, true, (124643/1000000)⟩, ⟨567, true, (7451/62500)⟩, ⟨67, true, (129173/1000000)⟩, ⟨237, true, (98597/500000)⟩, ⟨268, true, (9331/100000)⟩, ⟨236, true, (123751/1000000)⟩, ⟨56, false, (156237/250000)⟩, ⟨689, true, (143879/1000000)⟩, ⟨456, true, (138803/1000000)⟩, ⟨578, true, (47407/200000)⟩, ⟨179, true, (125479/1000000)⟩, ⟨123, true, (154827/500000)⟩, ⟨38, true, (811/6250)⟩, ⟨25, true, (62719/200000)⟩, ⟨27, true, (25519/200000)⟩, ⟨267, true, (133699/1000000)⟩, ⟨157, true, (114949/1000000)⟩, ⟨789, true, (152587/1000000)⟩, ⟨59, true, (69117/500000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 27, 28, 29, 30, 32, 37, 54, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 39, [10, 54, 50], ⟨234, true, (309751/1000000)⟩⟩, ⟨.polynomial 40, [9, 53, 46], ⟨239, true, (191597/500000)⟩⟩, ⟨.polynomial 42, [22, 11, 38], ⟨278, true, (320009/1000000)⟩⟩, ⟨.polynomial 44, [51, 50, 15], ⟨389, true, (329879/1000000)⟩⟩, ⟨.polynomial 45, [46, 9, 43], ⟨146, true, (310643/1000000)⟩⟩, ⟨.polynomial 46, [26, 19, 42], ⟨158, true, (55623/125000)⟩⟩, ⟨.polynomial 47, [45, 21, 41], ⟨169, true, (311479/1000000)⟩⟩, ⟨.polynomial 48, [44, 22, 29], ⟨189, true, (185533/500000)⟩⟩]
def state42 : List Endpoint := [⟨189, true, (185533/500000)⟩, ⟨169, true, (311479/1000000)⟩, ⟨158, true, (55623/125000)⟩, ⟨146, true, (310643/1000000)⟩, ⟨389, true, (329879/1000000)⟩, ⟨278, true, (320009/1000000)⟩, ⟨239, true, (191597/500000)⟩, ⟨234, true, (309751/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 1, [72, 68, 26, 25, 42], ⟨28, true, (60031/500000)⟩⟩, ⟨.polynomial 49, [69, 68, 32, 10, 40], ⟨15, true, (134431/1000000)⟩⟩, ⟨.polynomial 3, [71, 67, 33, 10, 42], ⟨79, true, (123343/1000000)⟩⟩, ⟨.polynomial 50, [14, 51, 1, 54, 36], ⟨59, true, (138377/1000000)⟩⟩, ⟨.polynomial 51, [56, 52, 55, 6, 37], ⟨589, true, (10219/62500)⟩⟩, ⟨.polynomial 64, [4, 25, 71, 64, 44], ⟨268, true, (18669/200000)⟩⟩, ⟨.polynomial 52, [74, 50, 72, 28, 16], ⟨568, true, (158449/1000000)⟩⟩, ⟨.polynomial 59, [73, 37, 72, 51, 17], ⟨689, true, (144077/1000000)⟩⟩]
def state43 : List Endpoint := [⟨689, true, (144077/1000000)⟩, ⟨568, true, (158449/1000000)⟩, ⟨268, true, (18669/200000)⟩, ⟨589, true, (10219/62500)⟩, ⟨59, true, (138377/1000000)⟩, ⟨79, true, (123343/1000000)⟩, ⟨15, true, (134431/1000000)⟩, ⟨28, true, (60031/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 12, [62, 4, 12, 77, 61, 76, 50], ⟨789, true, (30537/200000)⟩⟩, ⟨.polynomial 60, [18, 69, 9, 36, 76, 14, 48], ⟨127, true, (16109/125000)⟩⟩, ⟨.polynomial 55, [19, 42, 10, 79, 77, 32, 49], ⟨157, true, (28783/250000)⟩⟩, ⟨.polynomial 19, [18, 58, 74, 68, 35, 24, 46], ⟨267, true, (8361/62500)⟩⟩, ⟨.polynomial 62, [38, 56, 73, 78, 81, 6, 24], ⟨27, true, (127721/1000000)⟩⟩, ⟨.polynomial 21, [0, 82, 74], ⟨25, true, (313721/1000000)⟩⟩, ⟨.polynomial 25, [83, 54, 22], ⟨578, false, (234161/500000)⟩⟩, ⟨.polynomial 57, [30, 12, 58], ⟨69, true, (86379/250000)⟩⟩]
def state44 : List Endpoint := [⟨69, true, (86379/250000)⟩, ⟨578, false, (234161/500000)⟩, ⟨25, true, (313721/1000000)⟩, ⟨27, true, (127721/1000000)⟩, ⟨267, true, (8361/62500)⟩, ⟨157, true, (28783/250000)⟩, ⟨127, true, (16109/125000)⟩, ⟨789, true, (30537/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 63, [82, 55, 8], ⟨69, false, (319709/500000)⟩⟩, ⟨.polynomial 29, [5, 77, 60], ⟨269, true, (9993/31250)⟩⟩, ⟨.polynomial 31, [72, 28], ⟨38, true, (25993/200000)⟩⟩, ⟨.polynomial 33, [26], ⟨123, true, (309751/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [39, 34, 35, 89, 87, 68, 21], ⟨179, true, (15689/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [61, 43, 29, 90, 17, 86], ⟨79, true, (61697/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [62, 44, 30, 91, 63, 56], ⟨378, false, (421357/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 66, 1, 38, 34, 44, 74], ⟨457, true, (67491/500000)⟩⟩]
def state45 : List Endpoint := [⟨457, true, (67491/500000)⟩, ⟨378, false, (421357/1000000)⟩, ⟨79, true, (61697/500000)⟩, ⟨179, true, (15689/125000)⟩, ⟨123, true, (309751/1000000)⟩, ⟨38, true, (25993/200000)⟩, ⟨269, true, (9993/31250)⟩, ⟨69, false, (319709/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 67, 2, 39, 92, 17, 19], ⟨578, true, (237363/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [35, 69, 91, 40, 36, 1, 77], ⟨456, true, (5557/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [36, 70, 92, 41, 91, 17], ⟨689, true, (72047/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [66, 0, 11, 93, 67, 23], ⟨56, false, (312359/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [67, 1, 12, 94, 100, 92, 34], ⟨236, true, (12379/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [68, 2, 13, 95, 28, 88], ⟨268, true, (46687/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [69, 21, 8, 38, 102, 94, 36], ⟨237, true, (197349/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [69, 80, 1, 93, 18, 101, 39], ⟨67, true, (129199/1000000)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (129199/1000000)⟩, ⟨237, true, (197349/1000000)⟩, ⟨268, true, (46687/500000)⟩, ⟨236, true, (12379/100000)⟩, ⟨56, false, (312359/500000)⟩, ⟨689, true, (72047/500000)⟩, ⟨456, true, (5557/40000)⟩, ⟨578, true, (237363/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨67, true, (129199/1000000)⟩, ⟨237, true, (197349/1000000)⟩, ⟨268, true, (46687/500000)⟩, ⟨236, true, (12379/100000)⟩, ⟨56, false, (312359/500000)⟩, ⟨689, true, (72047/500000)⟩, ⟨456, true, (5557/40000)⟩, ⟨578, true, (237363/1000000)⟩, ⟨457, true, (67491/500000)⟩, ⟨378, false, (421357/1000000)⟩, ⟨179, true, (15689/125000)⟩, ⟨123, true, (309751/1000000)⟩, ⟨38, true, (25993/200000)⟩, ⟨269, true, (9993/31250)⟩, ⟨578, false, (234161/500000)⟩, ⟨25, true, (313721/1000000)⟩, ⟨27, true, (127721/1000000)⟩, ⟨267, true, (8361/62500)⟩, ⟨157, true, (28783/250000)⟩, ⟨127, true, (16109/125000)⟩, ⟨789, true, (30537/200000)⟩, ⟨59, true, (138377/1000000)⟩, ⟨146, true, (310643/1000000)⟩, ⟨18, true, (385477/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (5954434017/12500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 28, 35, 41, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [30, 41, 2, 54, 53, 8, 7], ⟨567, true, (119281/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [30, 19, 20, 54, 55, 7, 23], ⟨467, true, (124687/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [30, 7, 15, 4, 65, 25, 61], ⟨16, true, (39941/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 39, 51, 52, 29, 17], ⟨568, false, (72799/200000)⟩⟩, ⟨.polynomial 36, [66, 65, 12], ⟨45, true, (160491/500000)⟩⟩, ⟨.polynomial 0, [37, 66, 12], ⟨78, false, (136533/250000)⟩⟩, ⟨.polynomial 37, [3, 64, 44], ⟨18, true, (77141/200000)⟩⟩, ⟨.polynomial 38, [7, 65, 43], ⟨78, true, (315199/1000000)⟩⟩]
def state47 : List Endpoint := [⟨78, true, (315199/1000000)⟩, ⟨18, true, (77141/200000)⟩, ⟨78, false, (136533/250000)⟩, ⟨45, true, (160491/500000)⟩, ⟨568, false, (72799/200000)⟩, ⟨16, true, (39941/200000)⟩, ⟨467, true, (124687/1000000)⟩, ⟨567, true, (119281/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 39, [11, 62, 58], ⟨234, true, (30979/100000)⟩⟩, ⟨.polynomial 40, [10, 61, 54], ⟨239, true, (383349/1000000)⟩⟩, ⟨.polynomial 42, [27, 12, 46], ⟨278, true, (6403/20000)⟩⟩, ⟨.polynomial 44, [59, 58, 16], ⟨389, true, (165047/500000)⟩⟩, ⟨.polynomial 45, [54, 10, 51], ⟨146, true, (310687/1000000)⟩⟩, ⟨.polynomial 46, [31, 20, 50], ⟨158, true, (89099/200000)⟩⟩, ⟨.polynomial 47, [53, 24, 49], ⟨169, true, (38939/125000)⟩⟩, ⟨.polynomial 48, [52, 25, 35], ⟨189, true, (371197/1000000)⟩⟩]
def state48 : List Endpoint := [⟨189, true, (371197/1000000)⟩, ⟨169, true, (38939/125000)⟩, ⟨158, true, (89099/200000)⟩, ⟨146, true, (310687/1000000)⟩, ⟨389, true, (165047/500000)⟩, ⟨278, true, (6403/20000)⟩, ⟨239, true, (383349/1000000)⟩, ⟨234, true, (30979/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 1, [80, 76, 31, 28, 50], ⟨28, true, (60077/500000)⟩⟩, ⟨.polynomial 49, [77, 76, 38, 10, 48], ⟨15, true, (134529/1000000)⟩⟩, ⟨.polynomial 3, [79, 75, 39, 10, 50], ⟨79, true, (61699/500000)⟩⟩, ⟨.polynomial 50, [14, 59, 1, 62, 44], ⟨59, true, (138439/1000000)⟩⟩, ⟨.polynomial 51, [64, 60, 63, 6, 45], ⟨589, true, (8183/50000)⟩⟩, ⟨.polynomial 64, [4, 26, 79, 72, 52], ⟨268, true, (93389/1000000)⟩⟩, ⟨.polynomial 52, [82, 58, 80, 29, 16], ⟨568, true, (793/5000)⟩⟩, ⟨.polynomial 59, [81, 43, 80, 59, 17], ⟨689, true, (7209/50000)⟩⟩]
def state49 : List Endpoint := [⟨689, true, (7209/50000)⟩, ⟨568, true, (793/5000)⟩, ⟨268, true, (93389/1000000)⟩, ⟨589, true, (8183/50000)⟩, ⟨59, true, (138439/1000000)⟩, ⟨79, true, (61699/500000)⟩, ⟨15, true, (134529/1000000)⟩, ⟨28, true, (60077/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 12, [70, 4, 12, 85, 69, 84, 58], ⟨789, true, (19091/125000)⟩⟩, ⟨.polynomial 60, [18, 77, 9, 41, 84, 14, 56], ⟨127, true, (16123/125000)⟩⟩, ⟨.polynomial 55, [19, 50, 10, 87, 85, 33, 57], ⟨157, true, (115211/1000000)⟩⟩, ⟨.polynomial 19, [18, 66, 82, 76, 38, 25, 54], ⟨267, true, (133809/1000000)⟩⟩, ⟨.polynomial 62, [43, 64, 81, 86, 89, 6, 24], ⟨27, true, (127777/1000000)⟩⟩, ⟨.polynomial 21, [0, 90, 82], ⟨25, true, (313777/1000000)⟩⟩, ⟨.polynomial 25, [91, 62, 22], ⟨578, false, (58537/125000)⟩⟩, ⟨.polynomial 57, [31, 12, 66], ⟨69, true, (345597/1000000)⟩⟩]
def state50 : List Endpoint := [⟨69, true, (345597/1000000)⟩, ⟨578, false, (58537/125000)⟩, ⟨25, true, (313777/1000000)⟩, ⟨27, true, (127777/1000000)⟩, ⟨267, true, (133809/1000000)⟩, ⟨157, true, (115211/1000000)⟩, ⟨127, true, (16123/125000)⟩, ⟨789, true, (19091/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 63, [90, 63, 8], ⟨69, false, (127863/200000)⟩⟩, ⟨.polynomial 29, [5, 85, 68], ⟨269, true, (319809/1000000)⟩⟩, ⟨.polynomial 31, [80, 28], ⟨38, true, (65027/500000)⟩⟩, ⟨.polynomial 33, [26], ⟨123, true, (30979/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [40, 35, 36, 97, 95, 76, 21], ⟨179, true, (125529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [69, 44, 29, 98, 17, 94], ⟨79, true, (123421/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [70, 45, 30, 99, 71, 64], ⟨378, false, (105339/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 74, 1, 39, 34, 45, 82], ⟨457, true, (13503/100000)⟩⟩]
def state51 : List Endpoint := [⟨457, true, (13503/100000)⟩, ⟨378, false, (105339/250000)⟩, ⟨79, true, (123421/1000000)⟩, ⟨179, true, (125529/1000000)⟩, ⟨123, true, (30979/100000)⟩, ⟨38, true, (65027/500000)⟩, ⟨269, true, (319809/1000000)⟩, ⟨69, false, (127863/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨457, true, (13503/100000)⟩, ⟨378, false, (105339/250000)⟩, ⟨79, true, (123421/1000000)⟩, ⟨179, true, (125529/1000000)⟩, ⟨123, true, (30979/100000)⟩, ⟨38, true, (65027/500000)⟩, ⟨269, true, (319809/1000000)⟩, ⟨69, false, (127863/200000)⟩, ⟨69, true, (345597/1000000)⟩, ⟨578, false, (58537/125000)⟩, ⟨25, true, (313777/1000000)⟩, ⟨27, true, (127777/1000000)⟩, ⟨267, true, (133809/1000000)⟩, ⟨157, true, (115211/1000000)⟩, ⟨127, true, (16123/125000)⟩, ⟨789, true, (19091/125000)⟩, ⟨568, true, (793/5000)⟩, ⟨589, true, (8183/50000)⟩, ⟨59, true, (138439/1000000)⟩, ⟨28, true, (60077/500000)⟩, ⟨146, true, (310687/1000000)⟩, ⟨239, true, (383349/1000000)⟩, ⟨78, true, (315199/1000000)⟩, ⟨18, true, (77141/200000)⟩, ⟨78, false, (136533/250000)⟩, ⟨45, true, (160491/500000)⟩, ⟨67, true, (129199/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 23, 27, 30, 32, 33, 34, 35, 40, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 37, 2, 26, 62, 16, 17], ⟨578, true, (118753/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [25, 39, 61, 27, 26, 1, 47], ⟨456, true, (138979/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [26, 40, 62, 28, 61, 17], ⟨689, true, (36047/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [37, 0, 11, 63, 69, 61, 24], ⟨236, true, (123807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [38, 1, 12, 64, 23, 57], ⟨268, true, (46701/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [38, 48, 0, 61, 16, 69, 27], ⟨67, true, (12921/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 19, 20, 61, 62, 4, 26], ⟨467, true, (62353/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [38, 4, 13, 2, 72, 30, 68], ⟨16, true, (999/5000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (999/5000)⟩, ⟨467, true, (62353/500000)⟩, ⟨67, true, (12921/100000)⟩, ⟨268, true, (46701/500000)⟩, ⟨236, true, (123807/1000000)⟩, ⟨689, true, (36047/250000)⟩, ⟨456, true, (138979/1000000)⟩, ⟨578, true, (118753/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [9, 46, 58, 59, 37, 17], ⟨568, false, (18199/50000)⟩⟩, ⟨.polynomial 36, [73, 72, 9], ⟨45, true, (32103/100000)⟩⟩, ⟨.polynomial 0, [45, 73, 9], ⟨78, false, (545989/1000000)⟩⟩, ⟨.polynomial 37, [3, 71, 51], ⟨18, true, (1929/5000)⟩⟩, ⟨.polynomial 38, [6, 72, 50], ⟨78, true, (31521/100000)⟩⟩, ⟨.polynomial 39, [9, 69, 65], ⟨234, true, (309807/1000000)⟩⟩, ⟨.polynomial 42, [26, 9, 52], ⟨278, true, (320211/1000000)⟩⟩, ⟨.polynomial 44, [65, 64, 12], ⟨389, true, (82547/250000)⟩⟩]
def state53 : List Endpoint := [⟨389, true, (82547/250000)⟩, ⟨278, true, (320211/1000000)⟩, ⟨234, true, (309807/1000000)⟩, ⟨78, true, (31521/100000)⟩, ⟨18, true, (1929/5000)⟩, ⟨78, false, (545989/1000000)⟩, ⟨45, true, (32103/100000)⟩, ⟨568, false, (18199/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 45, [60, 9, 57], ⟨146, true, (155353/500000)⟩⟩, ⟨.polynomial 48, [56, 20, 32], ⟨189, true, (371257/1000000)⟩⟩, ⟨.polynomial 1, [84, 80, 28, 23, 54], ⟨28, true, (60097/500000)⟩⟩, ⟨.polynomial 49, [81, 80, 37, 7, 53], ⟨15, true, (33643/250000)⟩⟩, ⟨.polynomial 3, [83, 79, 38, 7, 55], ⟨79, true, (61711/500000)⟩⟩, ⟨.polynomial 50, [11, 63, 1, 66, 49], ⟨59, true, (138467/1000000)⟩⟩, ⟨.polynomial 64, [3, 19, 82, 75, 56], ⟨268, true, (93409/1000000)⟩⟩, ⟨.polynomial 59, [83, 38, 82, 61, 12], ⟨689, true, (5769/40000)⟩⟩]
def state54 : List Endpoint := [⟨689, true, (5769/40000)⟩, ⟨268, true, (93409/1000000)⟩, ⟨59, true, (138467/1000000)⟩, ⟨79, true, (61711/500000)⟩, ⟨15, true, (33643/250000)⟩, ⟨28, true, (60097/500000)⟩, ⟨189, true, (371257/1000000)⟩, ⟨146, true, (155353/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨689, true, (5769/40000)⟩, ⟨268, true, (93409/1000000)⟩, ⟨59, true, (138467/1000000)⟩, ⟨79, true, (61711/500000)⟩, ⟨28, true, (60097/500000)⟩, ⟨189, true, (371257/1000000)⟩, ⟨146, true, (155353/500000)⟩, ⟨389, true, (82547/250000)⟩, ⟨278, true, (320211/1000000)⟩, ⟨234, true, (309807/1000000)⟩, ⟨78, true, (31521/100000)⟩, ⟨18, true, (1929/5000)⟩, ⟨78, false, (545989/1000000)⟩, ⟨45, true, (32103/100000)⟩, ⟨568, false, (18199/50000)⟩, ⟨467, true, (62353/500000)⟩, ⟨67, true, (12921/100000)⟩, ⟨456, true, (138979/1000000)⟩, ⟨578, true, (118753/500000)⟩, ⟨123, true, (30979/100000)⟩, ⟨25, true, (313777/1000000)⟩, ⟨27, true, (127777/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 22, 23, 28, 34, 35, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 12, [39, 2, 7, 51, 38, 50, 29], ⟨789, true, (76373/500000)⟩⟩, ⟨.polynomial 60, [12, 44, 6, 22, 50, 9, 28], ⟨127, true, (129033/1000000)⟩⟩, ⟨.polynomial 55, [13, 24, 7, 53, 51, 20, 29], ⟨157, true, (23049/200000)⟩⟩, ⟨.polynomial 19, [12, 36, 49, 43, 22, 18, 26], ⟨267, true, (2091/15625)⟩⟩, ⟨.polynomial 62, [24, 35, 48, 52, 55, 5, 18], ⟨27, true, (127801/1000000)⟩⟩, ⟨.polynomial 57, [21, 8, 35], ⟨69, true, (10801/31250)⟩⟩, ⟨.polynomial 63, [54, 33, 6], ⟨69, false, (63927/100000)⟩⟩, ⟨.polynomial 29, [3, 50, 37], ⟨269, true, (19989/62500)⟩⟩]
def state55 : List Endpoint := [⟨269, true, (19989/62500)⟩, ⟨69, false, (63927/100000)⟩, ⟨69, true, (10801/31250)⟩, ⟨27, true, (127801/1000000)⟩, ⟨267, true, (2091/15625)⟩, ⟨157, true, (23049/200000)⟩, ⟨127, true, (129033/1000000)⟩, ⟨789, true, (76373/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [36, 26, 18, 59, 10, 55], ⟨79, true, (15429/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 39, 0, 25, 22, 26, 45], ⟨457, true, (135051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [22, 41, 58, 26, 23, 0, 47], ⟨456, true, (139003/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [23, 42, 59, 27, 58, 10], ⟨689, true, (36057/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [39, 0, 6, 60, 16, 54], ⟨268, true, (46707/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [39, 47, 0, 58, 8, 65, 23], ⟨67, true, (25843/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 11, 12, 58, 59, 3, 20], ⟨467, true, (24943/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [39, 3, 7, 2, 68, 26, 64], ⟨16, true, (199839/1000000)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (199839/1000000)⟩, ⟨467, true, (24943/200000)⟩, ⟨67, true, (25843/200000)⟩, ⟨268, true, (46707/500000)⟩, ⟨689, true, (36057/250000)⟩, ⟨456, true, (139003/1000000)⟩, ⟨457, true, (135051/1000000)⟩, ⟨79, true, (15429/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨16, true, (199839/1000000)⟩, ⟨467, true, (24943/200000)⟩, ⟨67, true, (25843/200000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 47, 48, 49, 51, 57, 64] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 37, [0, 8, 4], ⟨18, true, (385839/1000000)⟩⟩, ⟨.polynomial 38, [3, 9, 4], ⟨78, true, (63043/200000)⟩⟩, ⟨.polynomial 45, [8, 3, 7], ⟨146, true, (62143/200000)⟩⟩]
def state57 : List Endpoint := [⟨146, true, (62143/200000)⟩, ⟨78, true, (63043/200000)⟩, ⟨18, true, (385839/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-385839/1000000),[])]
def factor1 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-62143/200000),[])]
def factor2 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-63043/200000),[])]
def factor3 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (385839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((385839/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (62143/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((62143/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (63043/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((63043/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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

def terminalBox : Box := [((31/251),(15333/31250)), ((31/251),(92793/200000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((89223/200000),(3409/4000)), ((43301/200000),(28289/50000)), ((43301/200000),(576999/1000000)), ((1371/3125),(156699/200000)), ((163501/200000),1), ((31/251),(92793/200000)), ((31/251),(287709/500000)), ((163501/200000),1)]

def cutGroup0 : List Cut := [⟨0,0,false,(15333/31250)⟩, ⟨1,7,false,(28289/50000)⟩, ⟨2,9,true,(1371/3125)⟩, ⟨3,6,false,(3409/4000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  exact coordinate_bounds p hbox hs hstate57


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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmpmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpmmpp
