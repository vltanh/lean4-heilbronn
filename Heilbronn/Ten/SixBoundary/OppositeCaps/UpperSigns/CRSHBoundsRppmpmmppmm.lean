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

/-! The scalar contradiction of the CR/SH route BoundsRppmpmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmppmm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (34231150095003/50200000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨348, false, (17537877/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (6579854846901/10040000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨28, false, (5589370381/11000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (7035799250871/25100000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3460145153099/10040000000000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (261813189/787512500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (34231150095003/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((34231150095003/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (92793/200000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10402022333/12600200000))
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
    cap_seed hs (2,1,9) false (1210496874483/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1210496874483/2200000000000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,3,9) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (132498879/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((132498879/251000000))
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
    cap_seed hs (0,2,9) true (143004649/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((143004649/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (5589370381/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((5589370381/11000000000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 4 5 1 false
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3460145153099/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3460145153099/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (569776493/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-569776493/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (261813189/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-261813189/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107207/200000))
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
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 5 1 6 8
def clause : Clause := [[(-1,[156, 248]), (-1,[168, 245]), (1,[568, 124]), (-1,[158, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(1,[58, 269]), (-1,[589, 26]), (-1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 7 0 5 8 9
def clause : Clause := [[(-1,[58, 279]), (-1,[589, 27]), (1,[89, 257]), (-1,[59, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (-1,[178, 249]), (1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 7 2 4 5 6
def clause : Clause := [[(-1,[245, 167]), (1,[456, 127]), (-1,[256, 147]), (-1,[246, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (9,6,3,2,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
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
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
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
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (1,[38, 269]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,2,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C58.terms (by simpa [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.1
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 66, 44], ⟨126, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [10, 59, 31], ⟨127, false, (182113/500000)⟩⟩, ⟨.polynomial 2, [2, 33, 32], ⟨789, false, (61987/125000)⟩⟩, ⟨.polynomial 3, [95, 84, 93, 90, 29], ⟨13, true, (27463/250000)⟩⟩, ⟨.polynomial 4, [96, 76, 92, 90, 25], ⟨28, true, (54283/500000)⟩⟩, ⟨.polynomial 5, [97, 72, 95, 76, 32], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [98, 63, 94, 75, 31], ⟨239, true, (6383/62500)⟩⟩, ⟨.polynomial 7, [74, 70, 73, 71, 21], ⟨126, true, (36847/250000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (36847/250000)⟩, ⟨239, true, (6383/62500)⟩, ⟨123, true, (106073/1000000)⟩, ⟨28, true, (54283/500000)⟩, ⟨13, true, (27463/250000)⟩, ⟨789, false, (61987/125000)⟩, ⟨127, false, (182113/500000)⟩, ⟨126, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [100, 62, 95, 77, 30], ⟨235, true, (5541/50000)⟩⟩, ⟨.polynomial 9, [3, 64, 78, 65, 12], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 10, [0, 52, 77, 65, 17], ⟨248, true, (107961/1000000)⟩⟩, ⟨.polynomial 11, [78, 49, 72, 58, 22], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 12, [79, 43, 74, 55, 14], ⟨127, true, (120173/1000000)⟩⟩, ⟨.polynomial 13, [69, 44, 66, 56, 15], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 14, [80, 55, 77, 58, 13], ⟨456, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [89, 73, 88, 74, 12], ⟨27, true, (52323/500000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (52323/500000)⟩, ⟨456, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨248, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (5541/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [98, 51, 88, 62, 33], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 17, [92, 46, 89, 50, 33], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 18, [91, 75, 90, 76, 42], ⟨789, true, (6353/40000)⟩⟩, ⟨.polynomial 19, [97, 2, 91, 64, 38], ⟨589, true, (113071/1000000)⟩⟩, ⟨.polynomial 20, [88, 97, 67, 4, 87, 100, 31], ⟨47, true, (123209/1000000)⟩⟩, ⟨.polynomial 21, [53, 11, 70, 88, 73, 87, 33], ⟨136, true, (27513/200000)⟩⟩, ⟨.polynomial 22, [63, 11, 55, 90, 61, 88, 35], ⟨568, true, (9371/100000)⟩⟩, ⟨.polynomial 23, [3, 112, 95, 86, 101, 83, 40], ⟨269, true, (115237/1000000)⟩⟩]
def state2 : List Endpoint := [⟨269, true, (115237/1000000)⟩, ⟨568, true, (9371/100000)⟩, ⟨136, true, (27513/200000)⟩, ⟨47, true, (123209/1000000)⟩, ⟨589, true, (113071/1000000)⟩, ⟨789, true, (6353/40000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨489, true, (103239/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [103, 82, 4, 8, 102, 83, 39], ⟨257, true, (8599/62500)⟩⟩, ⟨.polynomial 25, [69, 83, 59, 90, 68, 1, 34], ⟨467, true, (127779/1000000)⟩⟩, ⟨.polynomial 26, [69, 83, 57, 91, 68, 84, 35], ⟨478, true, (77729/500000)⟩⟩, ⟨.polynomial 27, [22, 76, 99, 97, 115, 77, 35], ⟨36, true, (114759/1000000)⟩⟩, ⟨.polynomial 28, [98, 16, 77, 95, 21, 72, 35], ⟨269, true, (5933/50000)⟩⟩, ⟨.polynomial 29, [120, 70, 113, 92, 119, 14, 42], ⟨56, true, (64663/500000)⟩⟩, ⟨.polynomial 30, [98, 64, 93, 73, 96, 70, 28], ⟨456, true, (118731/1000000)⟩⟩, ⟨.polynomial 31, [97, 61, 2, 74, 96, 65, 29], ⟨469, true, (73207/500000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (73207/500000)⟩, ⟨456, true, (118731/1000000)⟩, ⟨56, true, (64663/500000)⟩, ⟨269, true, (5933/50000)⟩, ⟨36, true, (114759/1000000)⟩, ⟨478, true, (77729/500000)⟩, ⟨467, true, (127779/1000000)⟩, ⟨257, true, (8599/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨469, true, (73207/500000)⟩, ⟨456, true, (118731/1000000)⟩, ⟨56, true, (64663/500000)⟩, ⟨36, true, (114759/1000000)⟩, ⟨478, true, (77729/500000)⟩, ⟨467, true, (127779/1000000)⟩, ⟨257, true, (8599/62500)⟩, ⟨568, true, (9371/100000)⟩, ⟨136, true, (27513/200000)⟩, ⟨47, true, (123209/1000000)⟩, ⟨589, true, (113071/1000000)⟩, ⟨789, true, (6353/40000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (5541/50000)⟩, ⟨126, true, (36847/250000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨28, true, (54283/500000)⟩, ⟨13, true, (27463/250000)⟩, ⟨189, false, (34231150095003/50200000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨348, false, (17537877/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (6579854846901/10040000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨28, false, (5589370381/11000000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (261813189/787512500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 18, 19, 20, 22, 23, 24, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 75, 77, 78, 79, 80, 81, 83, 87, 88, 90, 92, 94, 95, 98, 99, 100, 101, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 117, 119, 120, 122, 123, 124] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [67, 78, 76, 69, 87, 49, 22], ⟨27, true, (114153/1000000)⟩⟩, ⟨.polynomial 33, [87, 53, 84, 65, 22, 55, 27], ⟨67, true, (49067/500000)⟩⟩, ⟨.polynomial 34, [18, 52, 74, 65, 21, 2, 31], ⟨269, true, (1571/12500)⟩⟩, ⟨.polynomial 35, [93, 56, 20, 79, 89, 70, 49], ⟨379, true, (99719/1000000)⟩⟩, ⟨.polynomial 36, [77, 52, 65, 71, 76, 57, 37], ⟨479, true, (24299/200000)⟩⟩, ⟨.polynomial 37, [4, 81, 72], ⟨29, true, (300153/1000000)⟩⟩, ⟨.polynomial 38, [15, 85, 64], ⟨14, true, (309209/1000000)⟩⟩, ⟨.polynomial 39, [16, 83, 2], ⟨49, true, (42213/125000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (42213/125000)⟩, ⟨14, true, (309209/1000000)⟩, ⟨29, true, (300153/1000000)⟩, ⟨479, true, (24299/200000)⟩, ⟨379, true, (99719/1000000)⟩, ⟨269, true, (1571/12500)⟩, ⟨67, true, (49067/500000)⟩, ⟨27, true, (114153/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [85, 45, 20], ⟨69, false, (331661/500000)⟩⟩, ⟨.polynomial 41, [85, 46, 20], ⟨78, false, (62467/100000)⟩⟩, ⟨.polynomial 42, [81, 80, 11], ⟨245, true, (304731/1000000)⟩⟩, ⟨.polynomial 43, [46, 25, 69], ⟨247, false, (331661/500000)⟩⟩, ⟨.polynomial 44, [18, 26, 68], ⟨125, true, (350757/1000000)⟩⟩, ⟨.polynomial 45, [83, 81, 20], ⟨258, true, (27971/100000)⟩⟩, ⟨.polynomial 46, [28, 81, 62], ⟨129, true, (306173/1000000)⟩⟩, ⟨.polynomial 47, [83, 12, 27], ⟨289, true, (338853/1000000)⟩⟩]
def state5 : List Endpoint := [⟨289, true, (338853/1000000)⟩, ⟨129, true, (306173/1000000)⟩, ⟨258, true, (27971/100000)⟩, ⟨125, true, (350757/1000000)⟩, ⟨247, false, (331661/500000)⟩, ⟨245, true, (304731/1000000)⟩, ⟨78, false, (62467/100000)⟩, ⟨69, false, (331661/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [45, 29, 74], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 49, [43, 30, 73], ⟨357, false, (331661/500000)⟩⟩, ⟨.polynomial 50, [76, 23, 70], ⟨146, true, (313779/1000000)⟩⟩, ⟨.polynomial 51, [77, 23, 68], ⟨148, true, (170729/500000)⟩⟩, ⟨.polynomial 52, [14, 11], ⟨26, true, (105531/1000000)⟩⟩, ⟨.polynomial 53, [83, 11], ⟨38, true, (21727/200000)⟩⟩, ⟨.polynomial 54, [72, 53], ⟨269, true, (64469/500000)⟩⟩, ⟨.polynomial 55, [85, 5], ⟨358, true, (49047/500000)⟩⟩]
def state6 : List Endpoint := [⟨358, true, (49047/500000)⟩, ⟨269, true, (64469/500000)⟩, ⟨38, true, (21727/200000)⟩, ⟨26, true, (105531/1000000)⟩, ⟨148, true, (170729/500000)⟩, ⟨146, true, (313779/1000000)⟩, ⟨357, false, (331661/500000)⟩, ⟨347, false, (331661/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [4, 46], ⟨489, true, (56927/500000)⟩⟩, ⟨.polynomial 57, [41], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 58, [109], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 59, [93], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [72, 95, 104, 27, 48, 65], ⟨78, false, (143157/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,1, false⟩, [73, 96, 105, 28, 117, 60], ⟨127, false, (44427/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,8, true⟩, [74, 97, 106, 29, 75, 60], ⟨278, false, (168323/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [75, 98, 107, 30, 116, 20, 90], ⟨457, true, (140729/1000000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (140729/1000000)⟩, ⟨278, false, (168323/250000)⟩, ⟨127, false, (44427/125000)⟩, ⟨78, false, (143157/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨489, true, (56927/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [76, 99, 108, 31, 113, 18, 42], ⟨578, true, (88041/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [77, 100, 109, 32, 108, 17], ⟨789, true, (33719/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [74, 92, 113, 43, 114, 93, 89], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [74, 91, 114, 117, 125, 52, 9], ⟨237, true, (97601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 92, 115, 118, 125, 25, 108], ⟨247, true, (341103/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 93, 116, 119, 16, 107, 55], ⟨267, true, (102429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [76, 45, 115, 40, 128, 55, 112], ⟨236, true, (9489/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [10, 86, 116, 37, 31, 34, 14], ⟨469, true, (3029/20000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (3029/20000)⟩, ⟨236, true, (9489/100000)⟩, ⟨267, true, (102429/1000000)⟩, ⟨247, true, (341103/1000000)⟩, ⟨237, true, (97601/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨789, true, (33719/200000)⟩, ⟨578, true, (88041/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨469, true, (3029/20000)⟩, ⟨236, true, (9489/100000)⟩, ⟨267, true, (102429/1000000)⟩, ⟨247, true, (341103/1000000)⟩, ⟨237, true, (97601/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨789, true, (33719/200000)⟩, ⟨578, true, (88041/500000)⟩, ⟨457, true, (140729/1000000)⟩, ⟨278, false, (168323/250000)⟩, ⟨127, false, (44427/125000)⟩, ⟨78, false, (143157/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨358, true, (49047/500000)⟩, ⟨269, true, (64469/500000)⟩, ⟨38, true, (21727/200000)⟩, ⟨148, true, (170729/500000)⟩, ⟨146, true, (313779/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨129, true, (306173/1000000)⟩, ⟨125, true, (350757/1000000)⟩, ⟨247, false, (331661/500000)⟩, ⟨245, true, (304731/1000000)⟩, ⟨14, true, (309209/1000000)⟩, ⟨29, true, (300153/1000000)⟩, ⟨379, true, (99719/1000000)⟩, ⟨67, true, (49067/500000)⟩, ⟨456, true, (118731/1000000)⟩, ⟨36, true, (114759/1000000)⟩, ⟨478, true, (77729/500000)⟩, ⟨467, true, (127779/1000000)⟩, ⟨568, true, (9371/100000)⟩, ⟨136, true, (27513/200000)⟩, ⟨589, true, (113071/1000000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨189, false, (34231150095003/50200000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨348, false, (17537877/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (6579854846901/10040000000000)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 25, 27, 28, 29, 33, 34, 36, 38, 41, 43, 44, 45, 47, 48, 50, 54, 55, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 110, 111, 112, 114, 115, 116, 117, 119, 120, 122, 123, 124, 125, 126, 128, 129, 130] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [11, 62, 86, 28, 88, 5, 35], ⟨569, true, (14049/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [12, 63, 87, 29, 85, 7], ⟨689, true, (140093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [55, 31, 82, 83, 84, 24], ⟨126, true, (148257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [56, 32, 83, 84, 55, 76], ⟨146, false, (610209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [57, 33, 84, 85, 54, 16], ⟨156, false, (322271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [57, 24, 2, 86, 43, 82], ⟨346, true, (1403/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [58, 25, 3, 87, 54, 46], ⟨169, false, (238627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [30, 39, 9, 88, 90, 83, 81], ⟨368, true, (119077/1000000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (119077/1000000)⟩, ⟨169, false, (238627/500000)⟩, ⟨346, true, (1403/12500)⟩, ⟨156, false, (322271/500000)⟩, ⟨146, false, (610209/1000000)⟩, ⟨126, true, (148257/1000000)⟩, ⟨689, true, (140093/1000000)⟩, ⟨569, true, (14049/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [57, 41, 87, 88, 86, 13, 14], ⟨679, true, (104103/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [57, 72, 87, 45, 10, 43, 84], ⟨367, true, (100851/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [58, 73, 88, 46, 90, 79, 9], ⟨567, true, (13481/100000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [20, 73, 90, 13, 35, 19, 83], ⟨456, true, (64419/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [32, 44, 2, 6, 25, 37, 99], ⟨16, true, (80851/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [57, 13, 88, 7, 109, 108, 39], ⟨26, true, (142117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [58, 14, 89, 8, 28, 96, 35], ⟨126, true, (100417/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [59, 15, 90, 9, 19, 18, 93], ⟨267, true, (121793/1000000)⟩⟩]
def state10 : List Endpoint := [⟨267, true, (121793/1000000)⟩, ⟨126, true, (100417/500000)⟩, ⟨26, true, (142117/1000000)⟩, ⟨16, true, (80851/500000)⟩, ⟨456, true, (64419/500000)⟩, ⟨567, true, (13481/100000)⟩, ⟨367, true, (100851/1000000)⟩, ⟨679, true, (104103/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [12, 82, 48, 86, 93, 50], ⟨137, true, (7921/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [58, 81, 48, 87, 63, 93], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [59, 82, 49, 88, 63, 60], ⟨378, false, (140677/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [14, 85, 8, 87, 112, 32, 49], ⟨37, true, (26237/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [13, 11, 83, 86, 114, 6, 46], ⟨27, true, (142937/1000000)⟩⟩, ⟨.polynomial 60, [105, 81], ⟨289, true, (193803/500000)⟩⟩, ⟨.polynomial 61, [104, 70], ⟨249, true, (3981/10000)⟩⟩, ⟨.polynomial 62, [9, 114, 104], ⟨24, true, (328117/1000000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (328117/1000000)⟩, ⟨249, true, (3981/10000)⟩, ⟨289, true, (193803/500000)⟩, ⟨27, true, (142937/1000000)⟩, ⟨37, true, (26237/125000)⟩, ⟨378, false, (140677/250000)⟩, ⟨347, false, (1297/2000)⟩, ⟨137, true, (7921/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨24, true, (328117/1000000)⟩, ⟨249, true, (3981/10000)⟩, ⟨289, true, (193803/500000)⟩, ⟨27, true, (142937/1000000)⟩, ⟨37, true, (26237/125000)⟩, ⟨378, false, (140677/250000)⟩, ⟨347, false, (1297/2000)⟩, ⟨137, true, (7921/62500)⟩, ⟨267, true, (121793/1000000)⟩, ⟨126, true, (100417/500000)⟩, ⟨16, true, (80851/500000)⟩, ⟨456, true, (64419/500000)⟩, ⟨567, true, (13481/100000)⟩, ⟨367, true, (100851/1000000)⟩, ⟨679, true, (104103/1000000)⟩, ⟨368, true, (119077/1000000)⟩, ⟨689, true, (140093/1000000)⟩, ⟨236, true, (9489/100000)⟩, ⟨579, true, (28993/250000)⟩, ⟨578, true, (88041/500000)⟩, ⟨457, true, (140729/1000000)⟩, ⟨127, false, (44427/125000)⟩, ⟨78, false, (143157/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨358, true, (49047/500000)⟩, ⟨269, true, (64469/500000)⟩, ⟨38, true, (21727/200000)⟩, ⟨148, true, (170729/500000)⟩, ⟨146, true, (313779/1000000)⟩, ⟨379, true, (99719/1000000)⟩, ⟨136, true, (27513/200000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨189, false, (34231150095003/50200000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 22, 25, 29, 31, 32, 34, 35, 36, 37, 39, 40, 41, 42, 43, 51, 58, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 120] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [3, 75, 68], ⟨29, true, (328937/1000000)⟩⟩, ⟨.polynomial 64, [5, 76, 31], ⟨39, true, (80523/200000)⟩⟩, ⟨.polynomial 65, [80, 77, 20], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 66, [13, 79, 60], ⟨18, true, (173851/500000)⟩⟩, ⟨.polynomial 67, [75, 74, 15], ⟨245, true, (157419/500000)⟩⟩, ⟨.polynomial 0, [50, 76, 14], ⟨146, false, (582661/1000000)⟩⟩, ⟨.polynomial 68, [15, 75, 63], ⟨128, true, (193417/500000)⟩⟩, ⟨.polynomial 69, [38, 22, 64], ⟨138, true, (174821/500000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (174821/500000)⟩, ⟨128, true, (193417/500000)⟩, ⟨146, false, (582661/1000000)⟩, ⟨245, true, (157419/500000)⟩, ⟨18, true, (173851/500000)⟩, ⟨59, true, (75493/250000)⟩, ⟨39, true, (80523/200000)⟩, ⟨29, true, (328937/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [15, 38, 63], ⟨139, true, (63891/200000)⟩⟩, ⟨.polynomial 71, [22, 24, 63], ⟨378, true, (9779/31250)⟩⟩, ⟨.polynomial 72, [25, 75, 26], ⟨389, true, (35217/100000)⟩⟩, ⟨.polynomial 73, [71, 23, 69], ⟨156, true, (32081/100000)⟩⟩, ⟨.polynomial 74, [72, 31, 68], ⟨158, true, (181041/500000)⟩⟩, ⟨.polynomial 75, [71, 68, 27], ⟨169, true, (290103/1000000)⟩⟩, ⟨.polynomial 4, [98, 88, 13, 41, 63], ⟨28, true, (120309/1000000)⟩⟩, ⟨.polynomial 76, [99, 82, 39, 48, 66], ⟨123, true, (22903/200000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (22903/200000)⟩, ⟨28, true, (120309/1000000)⟩, ⟨169, true, (290103/1000000)⟩, ⟨158, true, (181041/500000)⟩, ⟨156, true, (32081/100000)⟩, ⟨389, true, (35217/100000)⟩, ⟨378, true, (9779/31250)⟩, ⟨139, true, (63891/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 8, [100, 41, 98, 89, 66], ⟨235, true, (111717/1000000)⟩⟩, ⟨.polynomial 77, [101, 6, 15, 90, 67], ⟨239, true, (66487/500000)⟩⟩, ⟨.polynomial 9, [2, 84, 91, 85, 54], ⟨234, true, (108973/1000000)⟩⟩, ⟨.polynomial 10, [0, 47, 91, 85, 58], ⟨248, true, (116089/1000000)⟩⟩, ⟨.polynomial 78, [83, 52, 82, 48, 43], ⟨489, true, (17453/125000)⟩⟩, ⟨.polynomial 79, [84, 80, 83, 8, 44], ⟨589, true, (138309/1000000)⟩⟩, ⟨.polynomial 80, [94, 80, 31, 83, 16], ⟨127, true, (71413/500000)⟩⟩, ⟨.polynomial 81, [90, 81, 54, 84, 17], ⟨137, true, (16591/125000)⟩⟩]
def state14 : List Endpoint := [⟨137, true, (16591/125000)⟩, ⟨127, true, (71413/500000)⟩, ⟨589, true, (138309/1000000)⟩, ⟨489, true, (17453/125000)⟩, ⟨248, true, (116089/1000000)⟩, ⟨234, true, (108973/1000000)⟩, ⟨239, true, (66487/500000)⟩, ⟨235, true, (111717/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 18, [99, 26, 98, 92, 76], ⟨789, true, (176553/1000000)⟩⟩, ⟨.polynomial 21, [11, 6, 90, 97, 16, 96, 69], ⟨136, true, (359/2500)⟩⟩, ⟨.polynomial 22, [14, 6, 83, 21, 13, 97, 71], ⟨568, true, (57157/500000)⟩⟩, ⟨.polynomial 82, [55, 44, 19, 98, 93, 36, 66], ⟨268, true, (47687/500000)⟩⟩, ⟨.polynomial 25, [57, 96, 86, 29, 89, 54, 69], ⟨467, true, (35529/250000)⟩⟩, ⟨.polynomial 26, [90, 31, 85, 30, 57, 97, 70], ⟨478, true, (95257/500000)⟩⟩, ⟨.polynomial 83, [111, 6, 50, 54, 108, 97, 67], ⟨47, true, (144731/1000000)⟩⟩, ⟨.polynomial 27, [16, 96, 105, 48, 30, 46, 71], ⟨36, true, (66293/500000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (66293/500000)⟩, ⟨47, true, (144731/1000000)⟩, ⟨478, true, (95257/500000)⟩, ⟨467, true, (35529/250000)⟩, ⟨268, true, (47687/500000)⟩, ⟨568, true, (57157/500000)⟩, ⟨136, true, (359/2500)⟩, ⟨789, true, (176553/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 30, [27, 90, 102, 93, 103, 92, 53], ⟨456, true, (131051/1000000)⟩⟩, ⟨.polynomial 32, [101, 29, 108, 26, 32, 89, 67], ⟨27, true, (145041/1000000)⟩⟩, ⟨.polynomial 33, [116, 92, 113, 47, 58, 46, 71], ⟨67, true, (131889/1000000)⟩⟩, ⟨.polynomial 35, [119, 53, 18, 110, 117, 103, 88], ⟨379, true, (12867/125000)⟩⟩, ⟨.polynomial 36, [31, 91, 100, 104, 108, 54, 79], ⟨479, true, (144461/1000000)⟩⟩, ⟨.polynomial 37, [3, 112, 105], ⟨29, true, (331041/1000000)⟩⟩, ⟨.polynomial 39, [7, 113, 1], ⟨49, true, (23887/62500)⟩⟩, ⟨.polynomial 84, [4, 115, 93], ⟨78, true, (317889/1000000)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (317889/1000000)⟩, ⟨49, true, (23887/62500)⟩, ⟨29, true, (331041/1000000)⟩, ⟨479, true, (144461/1000000)⟩, ⟨379, true, (12867/125000)⟩, ⟨67, true, (131889/1000000)⟩, ⟨27, true, (145041/1000000)⟩, ⟨456, true, (131051/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨78, true, (317889/1000000)⟩, ⟨49, true, (23887/62500)⟩, ⟨29, true, (331041/1000000)⟩, ⟨479, true, (144461/1000000)⟩, ⟨379, true, (12867/125000)⟩, ⟨67, true, (131889/1000000)⟩, ⟨27, true, (145041/1000000)⟩, ⟨456, true, (131051/1000000)⟩, ⟨36, true, (66293/500000)⟩, ⟨47, true, (144731/1000000)⟩, ⟨478, true, (95257/500000)⟩, ⟨467, true, (35529/250000)⟩, ⟨268, true, (47687/500000)⟩, ⟨568, true, (57157/500000)⟩, ⟨136, true, (359/2500)⟩, ⟨789, true, (176553/1000000)⟩, ⟨127, true, (71413/500000)⟩, ⟨589, true, (138309/1000000)⟩, ⟨489, true, (17453/125000)⟩, ⟨234, true, (108973/1000000)⟩, ⟨239, true, (66487/500000)⟩, ⟨123, true, (22903/200000)⟩, ⟨28, true, (120309/1000000)⟩, ⟨169, true, (290103/1000000)⟩, ⟨158, true, (181041/500000)⟩, ⟨156, true, (32081/100000)⟩, ⟨378, true, (9779/31250)⟩, ⟨146, false, (582661/1000000)⟩, ⟨59, true, (75493/250000)⟩, ⟨24, true, (328117/1000000)⟩, ⟨289, true, (193803/500000)⟩, ⟨378, false, (140677/250000)⟩, ⟨347, false, (1297/2000)⟩, ⟨267, true, (121793/1000000)⟩, ⟨126, true, (100417/500000)⟩, ⟨679, true, (104103/1000000)⟩, ⟨78, false, (143157/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 30, 34, 37, 40, 42, 45, 46, 48, 49, 54, 62, 63, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [5, 77, 35], ⟨69, true, (10281/31250)⟩⟩, ⟨.polynomial 42, [74, 73, 8], ⟨245, true, (317051/1000000)⟩⟩, ⟨.polynomial 43, [51, 18, 66], ⟨247, false, (640669/1000000)⟩⟩, ⟨.polynomial 45, [75, 15, 16], ⟨258, true, (9459/31250)⟩⟩, ⟨.polynomial 46, [20, 75, 62], ⟨129, true, (164413/500000)⟩⟩, ⟨.polynomial 50, [69, 16, 66], ⟨146, true, (82029/250000)⟩⟩, ⟨.polynomial 51, [70, 16, 65], ⟨148, true, (188257/500000)⟩⟩, ⟨.polynomial 86, [6, 63], ⟨269, true, (72883/500000)⟩⟩]
def state17 : List Endpoint := [⟨269, true, (72883/500000)⟩, ⟨148, true, (188257/500000)⟩, ⟨146, true, (82029/250000)⟩, ⟨129, true, (164413/500000)⟩, ⟨258, true, (9459/31250)⟩, ⟨247, false, (640669/1000000)⟩, ⟨245, true, (317051/1000000)⟩, ⟨69, true, (10281/31250)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [34, 44], ⟨38, true, (27553/200000)⟩⟩, ⟨.polynomial 87, [32, 36], ⟨149, true, (124871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [66, 81, 87, 16, 32, 60], ⟨78, false, (71339/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [67, 82, 88, 17, 94, 9, 76], ⟨457, true, (7137/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [64, 76, 91, 21, 40, 77, 74], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 76, 92, 93, 42, 11, 87], ⟨247, true, (185863/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [3, 71, 92, 19, 15, 17, 32], ⟨469, true, (179939/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [4, 72, 93, 20, 43, 2, 32], ⟨569, true, (76581/500000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (76581/500000)⟩, ⟨469, true, (179939/1000000)⟩, ⟨247, true, (185863/500000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨457, true, (7137/50000)⟩, ⟨78, false, (71339/125000)⟩, ⟨149, true, (124871/1000000)⟩, ⟨38, true, (27553/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [5, 73, 94, 21, 92, 31], ⟨689, true, (7093/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [67, 0, 16, 95, 103, 92, 37], ⟨236, true, (97241/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [68, 33, 95, 18, 104, 93, 38], ⟨237, true, (107497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [68, 13, 53, 92, 68], ⟨126, false, (455379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [69, 14, 54, 93, 68, 15], ⟨269, false, (420489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [70, 15, 55, 94, 40, 91], ⟨346, true, (11443/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [71, 16, 56, 95, 20, 89], ⟨456, true, (8237/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [72, 17, 57, 96, 70, 60], ⟨156, false, (62807/100000)⟩⟩]
def state19 : List Endpoint := [⟨156, false, (62807/100000)⟩, ⟨456, true, (8237/62500)⟩, ⟨346, true, (11443/100000)⟩, ⟨269, false, (420489/1000000)⟩, ⟨126, false, (455379/1000000)⟩, ⟨237, true, (107497/1000000)⟩, ⟨236, true, (97241/1000000)⟩, ⟨689, true, (7093/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [73, 18, 58, 97, 69, 63], ⟨169, false, (5901/12500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [22, 36, 58, 98, 100, 94, 51], ⟨368, true, (31231/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [72, 39, 38, 98, 28, 54, 102], ⟨69, true, (4377/12500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [73, 40, 39, 99, 98, 14, 42], ⟨679, true, (52697/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [73, 86, 99, 44, 10, 42, 96], ⟨367, true, (102269/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [74, 87, 100, 45, 101, 54, 13], ⟨567, true, (147121/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [75, 88, 101, 46, 26, 54, 47], ⟨578, true, (40783/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [63, 42, 2, 9, 52, 105, 47], ⟨126, true, (42179/200000)⟩⟩]
def state20 : List Endpoint := [⟨126, true, (42179/200000)⟩, ⟨578, true, (40783/200000)⟩, ⟨567, true, (147121/1000000)⟩, ⟨367, true, (102269/1000000)⟩, ⟨679, true, (52697/500000)⟩, ⟨69, true, (4377/12500)⟩, ⟨368, true, (31231/250000)⟩, ⟨169, false, (5901/12500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨126, true, (42179/200000)⟩, ⟨578, true, (40783/200000)⟩, ⟨567, true, (147121/1000000)⟩, ⟨367, true, (102269/1000000)⟩, ⟨679, true, (52697/500000)⟩, ⟨69, true, (4377/12500)⟩, ⟨368, true, (31231/250000)⟩, ⟨169, false, (5901/12500)⟩, ⟨156, false, (62807/100000)⟩, ⟨456, true, (8237/62500)⟩, ⟨346, true, (11443/100000)⟩, ⟨269, false, (420489/1000000)⟩, ⟨126, false, (455379/1000000)⟩, ⟨237, true, (107497/1000000)⟩, ⟨236, true, (97241/1000000)⟩, ⟨689, true, (7093/50000)⟩, ⟨469, true, (179939/1000000)⟩, ⟨247, true, (185863/500000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨457, true, (7137/50000)⟩, ⟨78, false, (71339/125000)⟩, ⟨149, true, (124871/1000000)⟩, ⟨38, true, (27553/200000)⟩, ⟨269, true, (72883/500000)⟩, ⟨148, true, (188257/500000)⟩, ⟨146, true, (82029/250000)⟩, ⟨49, true, (23887/62500)⟩, ⟨29, true, (331041/1000000)⟩, ⟨479, true, (144461/1000000)⟩, ⟨379, true, (12867/125000)⟩, ⟨36, true, (66293/500000)⟩, ⟨467, true, (35529/250000)⟩, ⟨136, true, (359/2500)⟩, ⟨234, true, (108973/1000000)⟩, ⟨146, false, (582661/1000000)⟩, ⟨24, true, (328117/1000000)⟩, ⟨289, true, (193803/500000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 33, 34, 35, 36, 40, 43, 46, 51, 59, 61, 62, 63, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [43, 16, 69, 10, 86, 35, 27], ⟨26, true, (152481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [44, 17, 70, 11, 14, 18, 73], ⟨267, true, (127559/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [36, 64, 33, 67, 77, 2], ⟨127, true, (9027/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [11, 65, 5, 67, 87, 42, 33], ⟨37, true, (113311/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [11, 8, 63, 66, 89, 3, 31], ⟨27, true, (151611/1000000)⟩⟩, ⟨.polynomial 62, [4, 88, 79], ⟨24, true, (338481/1000000)⟩⟩, ⟨.polynomial 63, [1, 84, 78], ⟨29, true, (337611/1000000)⟩⟩, ⟨.polynomial 64, [3, 85, 36], ⟨39, true, (211279/500000)⟩⟩]
def state21 : List Endpoint := [⟨39, true, (211279/500000)⟩, ⟨29, true, (337611/1000000)⟩, ⟨24, true, (338481/1000000)⟩, ⟨27, true, (151611/1000000)⟩, ⟨37, true, (113311/500000)⟩, ⟨127, true, (9027/62500)⟩, ⟨267, true, (127559/1000000)⟩, ⟨26, true, (152481/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [89, 86, 26], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 67, [83, 82, 18], ⟨245, true, (9931/31250)⟩⟩, ⟨.polynomial 0, [60, 84, 10], ⟨146, false, (2863/5000)⟩⟩, ⟨.polynomial 88, [61, 8, 76], ⟨247, false, (639063/1000000)⟩⟩, ⟨.polynomial 89, [86, 35, 28], ⟨249, true, (83741/200000)⟩⟩, ⟨.polynomial 69, [45, 19, 74], ⟨138, true, (90381/250000)⟩⟩, ⟨.polynomial 71, [17, 20, 72], ⟨378, true, (320193/1000000)⟩⟩, ⟨.polynomial 72, [21, 84, 30], ⟨389, true, (44973/125000)⟩⟩]
def state22 : List Endpoint := [⟨389, true, (44973/125000)⟩, ⟨378, true, (320193/1000000)⟩, ⟨138, true, (90381/250000)⟩, ⟨249, true, (83741/200000)⟩, ⟨247, false, (639063/1000000)⟩, ⟨146, false, (2863/5000)⟩, ⟨245, true, (9931/31250)⟩, ⟨59, true, (304809/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 73, [80, 18, 78], ⟨156, true, (333121/1000000)⟩⟩, ⟨.polynomial 74, [81, 18, 77], ⟨158, true, (77983/200000)⟩⟩, ⟨.polynomial 75, [80, 77, 22], ⟨169, true, (145697/500000)⟩⟩, ⟨.polynomial 4, [105, 96, 12, 41, 73], ⟨28, true, (66619/500000)⟩⟩, ⟨.polynomial 76, [106, 91, 59, 53, 76], ⟨123, true, (1149/10000)⟩⟩, ⟨.polynomial 77, [107, 5, 13, 97, 76], ⟨239, true, (137829/1000000)⟩⟩, ⟨.polynomial 9, [1, 92, 98, 93, 63], ⟨234, true, (4361/40000)⟩⟩, ⟨.polynomial 90, [0, 48, 97, 94, 73], ⟨346, true, (2289/20000)⟩⟩]
def state23 : List Endpoint := [⟨346, true, (2289/20000)⟩, ⟨234, true, (4361/40000)⟩, ⟨239, true, (137829/1000000)⟩, ⟨123, true, (1149/10000)⟩, ⟨28, true, (66619/500000)⟩, ⟨169, true, (145697/500000)⟩, ⟨158, true, (77983/200000)⟩, ⟨156, true, (333121/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 10, [1, 48, 99, 94, 68], ⟨248, true, (12047/100000)⟩⟩, ⟨.polynomial 78, [92, 46, 91, 49, 63], ⟨489, true, (152381/1000000)⟩⟩, ⟨.polynomial 79, [93, 89, 92, 8, 64], ⟨589, true, (9173/62500)⟩⟩, ⟨.polynomial 80, [102, 89, 27, 92, 16], ⟨127, true, (14697/100000)⟩⟩, ⟨.polynomial 81, [99, 90, 60, 93, 17], ⟨137, true, (3401/25000)⟩⟩, ⟨.polynomial 14, [103, 12, 102, 54, 41], ⟨456, true, (135041/1000000)⟩⟩, ⟨.polynomial 91, [92, 7, 33, 105, 1, 104, 18], ⟨136, true, (146723/1000000)⟩⟩, ⟨.polynomial 22, [14, 6, 92, 21, 13, 105, 81], ⟨568, true, (30219/250000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (30219/250000)⟩, ⟨136, true, (146723/1000000)⟩, ⟨456, true, (135041/1000000)⟩, ⟨137, true, (3401/25000)⟩, ⟨127, true, (14697/100000)⟩, ⟨589, true, (9173/62500)⟩, ⟨489, true, (152381/1000000)⟩, ⟨248, true, (12047/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 92, [98, 31, 23, 106, 58, 105, 43], ⟨45, true, (185669/1000000)⟩⟩, ⟨.polynomial 82, [57, 47, 19, 107, 103, 33, 77], ⟨268, true, (102507/1000000)⟩⟩, ⟨.polynomial 25, [59, 106, 96, 21, 99, 57, 80], ⟨467, true, (75433/500000)⟩⟩, ⟨.polynomial 26, [100, 71, 95, 22, 59, 107, 81], ⟨478, true, (99961/500000)⟩⟩, ⟨.polynomial 83, [3, 7, 55, 75, 117, 107, 78], ⟨47, true, (14789/100000)⟩⟩, ⟨.polynomial 27, [17, 106, 114, 51, 30, 43, 82], ⟨36, true, (557/4000)⟩⟩, ⟨.polynomial 33, [122, 100, 120, 41, 77, 40, 80], ⟨67, true, (136259/1000000)⟩⟩, ⟨.polynomial 93, [16, 98, 110, 111, 18, 67, 89], ⟨379, true, (52071/500000)⟩⟩]
def state25 : List Endpoint := [⟨379, true, (52071/500000)⟩, ⟨67, true, (136259/1000000)⟩, ⟨36, true, (557/4000)⟩, ⟨47, true, (14789/100000)⟩, ⟨478, true, (99961/500000)⟩, ⟨467, true, (75433/500000)⟩, ⟨268, true, (102507/1000000)⟩, ⟨45, true, (185669/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨379, true, (52071/500000)⟩, ⟨67, true, (136259/1000000)⟩, ⟨36, true, (557/4000)⟩, ⟨47, true, (14789/100000)⟩, ⟨478, true, (99961/500000)⟩, ⟨467, true, (75433/500000)⟩, ⟨268, true, (102507/1000000)⟩, ⟨45, true, (185669/1000000)⟩, ⟨568, true, (30219/250000)⟩, ⟨136, true, (146723/1000000)⟩, ⟨456, true, (135041/1000000)⟩, ⟨137, true, (3401/25000)⟩, ⟨127, true, (14697/100000)⟩, ⟨589, true, (9173/62500)⟩, ⟨489, true, (152381/1000000)⟩, ⟨346, true, (2289/20000)⟩, ⟨234, true, (4361/40000)⟩, ⟨239, true, (137829/1000000)⟩, ⟨123, true, (1149/10000)⟩, ⟨28, true, (66619/500000)⟩, ⟨169, true, (145697/500000)⟩, ⟨158, true, (77983/200000)⟩, ⟨156, true, (333121/1000000)⟩, ⟨378, true, (320193/1000000)⟩, ⟨146, false, (2863/5000)⟩, ⟨245, true, (9931/31250)⟩, ⟨59, true, (304809/1000000)⟩, ⟨29, true, (337611/1000000)⟩, ⟨24, true, (338481/1000000)⟩, ⟨27, true, (151611/1000000)⟩, ⟨267, true, (127559/1000000)⟩, ⟨126, true, (42179/200000)⟩, ⟨367, true, (102269/1000000)⟩, ⟨69, true, (4377/12500)⟩, ⟨689, true, (7093/50000)⟩, ⟨469, true, (179939/1000000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨78, false, (71339/125000)⟩, ⟨269, true, (72883/500000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 30, 31, 33, 34, 35, 38, 40, 43, 45, 55, 56, 58, 60, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 36, [25, 61, 70, 74, 77, 36, 50], ⟨479, true, (73567/500000)⟩⟩, ⟨.polynomial 39, [4, 81, 0], ⟨49, true, (48503/125000)⟩⟩, ⟨.polynomial 84, [3, 83, 62], ⟨78, true, (322259/1000000)⟩⟩, ⟨.polynomial 42, [79, 78, 13], ⟨245, true, (321041/1000000)⟩⟩, ⟨.polynomial 43, [56, 16, 71], ⟨247, false, (25461/40000)⟩⟩, ⟨.polynomial 45, [80, 11, 13], ⟨258, true, (316383/1000000)⟩⟩, ⟨.polynomial 46, [18, 80, 67], ⟨129, true, (33297/100000)⟩⟩, ⟨.polynomial 47, [13, 45, 41], ⟨289, true, (390133/1000000)⟩⟩]
def state26 : List Endpoint := [⟨289, true, (390133/1000000)⟩, ⟨129, true, (33297/100000)⟩, ⟨258, true, (316383/1000000)⟩, ⟨247, false, (25461/40000)⟩, ⟨245, true, (321041/1000000)⟩, ⟨78, true, (322259/1000000)⟩, ⟨49, true, (48503/125000)⟩, ⟨479, true, (73567/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [54, 19, 75], ⟨347, false, (129491/200000)⟩⟩, ⟨.polynomial 94, [24, 41, 14], ⟨347, true, (73517/200000)⟩⟩, ⟨.polynomial 95, [25, 81, 45], ⟨349, true, (387389/1000000)⟩⟩, ⟨.polynomial 50, [78, 16, 75], ⟨146, true, (168433/500000)⟩⟩, ⟨.polynomial 51, [79, 16, 74], ⟨148, true, (192961/500000)⟩⟩, ⟨.polynomial 86, [46, 72], ⟨269, true, (31029/200000)⟩⟩, ⟨.polynomial 53, [37, 51], ⟨38, true, (141563/1000000)⟩⟩, ⟨.polynomial 87, [35, 39], ⟨149, true, (128293/1000000)⟩⟩]
def state27 : List Endpoint := [⟨149, true, (128293/1000000)⟩, ⟨38, true, (141563/1000000)⟩, ⟨269, true, (31029/200000)⟩, ⟨148, true, (192961/500000)⟩, ⟨146, true, (168433/500000)⟩, ⟨349, true, (387389/1000000)⟩, ⟨347, true, (73517/200000)⟩, ⟨347, false, (129491/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [75, 90, 96, 45, 35, 69], ⟨78, false, (568601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [76, 91, 97, 46, 24, 13, 85], ⟨457, true, (2907/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [77, 92, 98, 47, 97, 10], ⟨789, true, (35393/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [74, 86, 101, 22, 45, 87, 84], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [74, 86, 102, 103, 48, 16, 97], ⟨247, true, (94013/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [4, 81, 102, 22, 19, 20, 35], ⟨469, true, (187791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [5, 82, 103, 23, 48, 2, 35], ⟨569, true, (7807/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 83, 104, 24, 102, 4], ⟨689, true, (71227/500000)⟩⟩]
def state28 : List Endpoint := [⟨689, true, (71227/500000)⟩, ⟨569, true, (7807/50000)⟩, ⟨469, true, (187791/1000000)⟩, ⟨247, true, (94013/250000)⟩, ⟨579, true, (2979/25000)⟩, ⟨789, true, (35393/200000)⟩, ⟨457, true, (2907/20000)⟩, ⟨78, false, (568601/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [77, 0, 57, 105, 112, 102, 41], ⟨236, true, (24439/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [78, 6, 105, 22, 113, 103, 42], ⟨237, true, (54741/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [78, 14, 57, 102, 78], ⟨126, false, (446629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [79, 15, 58, 103, 78, 20], ⟨269, false, (411299/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [80, 16, 59, 104, 44, 101], ⟨346, true, (57769/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [81, 17, 60, 105, 25, 99], ⟨456, true, (136491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [82, 18, 61, 106, 80, 70], ⟨156, false, (155487/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [83, 19, 62, 107, 79, 73], ⟨169, false, (471089/1000000)⟩⟩]
def state29 : List Endpoint := [⟨169, false, (471089/1000000)⟩, ⟨156, false, (155487/250000)⟩, ⟨456, true, (136491/1000000)⟩, ⟨346, true, (57769/500000)⟩, ⟨269, false, (411299/1000000)⟩, ⟨126, false, (446629/1000000)⟩, ⟨237, true, (54741/500000)⟩, ⟨236, true, (24439/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [27, 37, 62, 108, 110, 104, 55], ⟨368, true, (63097/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [82, 41, 39, 108, 60, 59, 112], ⟨69, true, (70691/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [83, 42, 40, 109, 108, 14, 15], ⟨679, true, (105707/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [83, 96, 109, 47, 10, 44, 106], ⟨367, true, (25721/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [84, 97, 110, 48, 111, 58, 13], ⟨567, true, (3009/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [85, 98, 111, 49, 31, 58, 50], ⟨578, true, (216533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [84, 105, 49, 28, 54, 90], ⟨247, false, (317943/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [30, 44, 3, 10, 57, 116, 51], ⟨126, true, (53161/250000)⟩⟩]
def state30 : List Endpoint := [⟨126, true, (53161/250000)⟩, ⟨247, false, (317943/500000)⟩, ⟨578, true, (216533/1000000)⟩, ⟨567, true, (3009/20000)⟩, ⟨367, true, (25721/250000)⟩, ⟨679, true, (105707/1000000)⟩, ⟨69, true, (70691/200000)⟩, ⟨368, true, (63097/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨126, true, (53161/250000)⟩, ⟨247, false, (317943/500000)⟩, ⟨578, true, (216533/1000000)⟩, ⟨567, true, (3009/20000)⟩, ⟨367, true, (25721/250000)⟩, ⟨679, true, (105707/1000000)⟩, ⟨69, true, (70691/200000)⟩, ⟨368, true, (63097/500000)⟩, ⟨169, false, (471089/1000000)⟩, ⟨156, false, (155487/250000)⟩, ⟨456, true, (136491/1000000)⟩, ⟨346, true, (57769/500000)⟩, ⟨269, false, (411299/1000000)⟩, ⟨126, false, (446629/1000000)⟩, ⟨237, true, (54741/500000)⟩, ⟨236, true, (24439/250000)⟩, ⟨689, true, (71227/500000)⟩, ⟨469, true, (187791/1000000)⟩, ⟨247, true, (94013/250000)⟩, ⟨579, true, (2979/25000)⟩, ⟨457, true, (2907/20000)⟩, ⟨78, false, (568601/1000000)⟩, ⟨149, true, (128293/1000000)⟩, ⟨38, true, (141563/1000000)⟩, ⟨269, true, (31029/200000)⟩, ⟨148, true, (192961/500000)⟩, ⟨146, true, (168433/500000)⟩, ⟨349, true, (387389/1000000)⟩, ⟨49, true, (48503/125000)⟩, ⟨479, true, (73567/500000)⟩, ⟨379, true, (52071/500000)⟩, ⟨36, true, (557/4000)⟩, ⟨268, true, (102507/1000000)⟩, ⟨136, true, (146723/1000000)⟩, ⟨489, true, (152381/1000000)⟩, ⟨234, true, (4361/40000)⟩, ⟨29, true, (337611/1000000)⟩, ⟨24, true, (338481/1000000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 38, 39, 40, 42, 46, 49, 54, 56, 67, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [44, 17, 70, 11, 87, 37, 36], ⟨26, true, (19361/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [45, 18, 71, 12, 15, 19, 74], ⟨267, true, (25727/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [40, 61, 9, 6, 29, 31, 36], ⟨469, true, (939/5000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 66, 6, 68, 88, 43, 34], ⟨37, true, (232387/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [12, 9, 64, 67, 90, 3, 40], ⟨27, true, (153507/1000000)⟩⟩, ⟨.polynomial 62, [4, 89, 80], ⟨24, true, (42611/125000)⟩⟩, ⟨.polynomial 63, [1, 85, 79], ⟨29, true, (339507/1000000)⟩⟩, ⟨.polynomial 64, [3, 86, 37], ⟨39, true, (429529/1000000)⟩⟩]
def state31 : List Endpoint := [⟨39, true, (429529/1000000)⟩, ⟨29, true, (339507/1000000)⟩, ⟨24, true, (42611/125000)⟩, ⟨27, true, (153507/1000000)⟩, ⟨37, true, (232387/1000000)⟩, ⟨469, true, (939/5000)⟩, ⟨267, true, (25727/200000)⟩, ⟨26, true, (19361/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 65, [90, 87, 27], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 67, [84, 83, 19], ⟨245, true, (322491/1000000)⟩⟩, ⟨.polynomial 0, [61, 85, 10], ⟨146, false, (570851/1000000)⟩⟩, ⟨.polynomial 89, [86, 35, 8], ⟨249, true, (87189/200000)⟩⟩, ⟨.polynomial 96, [44, 36, 28], ⟨289, true, (200053/500000)⟩⟩, ⟨.polynomial 69, [46, 20, 75], ⟨138, true, (365917/1000000)⟩⟩, ⟨.polynomial 71, [18, 21, 73], ⟨378, true, (161039/500000)⟩⟩, ⟨.polynomial 72, [22, 85, 31], ⟨389, true, (22603/62500)⟩⟩]
def state32 : List Endpoint := [⟨389, true, (22603/62500)⟩, ⟨378, true, (161039/500000)⟩, ⟨138, true, (365917/1000000)⟩, ⟨289, true, (200053/500000)⟩, ⟨249, true, (87189/200000)⟩, ⟨146, false, (570851/1000000)⟩, ⟨245, true, (322491/1000000)⟩, ⟨59, true, (7629/25000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 73, [81, 19, 79], ⟨156, true, (6729/20000)⟩⟩, ⟨.polynomial 74, [82, 19, 78], ⟨158, true, (402533/1000000)⟩⟩, ⟨.polynomial 75, [81, 78, 23], ⟨169, true, (291707/1000000)⟩⟩, ⟨.polynomial 4, [106, 97, 12, 42, 74], ⟨28, true, (135099/1000000)⟩⟩, ⟨.polynomial 76, [107, 92, 60, 55, 77], ⟨123, true, (114917/1000000)⟩⟩, ⟨.polynomial 77, [108, 5, 13, 98, 77], ⟨239, true, (27877/200000)⟩⟩, ⟨.polynomial 9, [1, 93, 99, 94, 64], ⟨234, true, (109027/1000000)⟩⟩, ⟨.polynomial 90, [0, 49, 98, 95, 74], ⟨346, true, (115539/1000000)⟩⟩]
def state33 : List Endpoint := [⟨346, true, (115539/1000000)⟩, ⟨234, true, (109027/1000000)⟩, ⟨239, true, (27877/200000)⟩, ⟨123, true, (114917/1000000)⟩, ⟨28, true, (135099/1000000)⟩, ⟨169, true, (291707/1000000)⟩, ⟨158, true, (402533/1000000)⟩, ⟨156, true, (6729/20000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 10, [1, 49, 100, 95, 69], ⟨248, true, (121641/1000000)⟩⟩, ⟨.polynomial 78, [93, 47, 92, 50, 64], ⟨489, true, (156281/1000000)⟩⟩, ⟨.polynomial 79, [94, 90, 93, 8, 65], ⟨589, true, (150603/1000000)⟩⟩, ⟨.polynomial 80, [103, 90, 27, 93, 16], ⟨127, true, (29541/200000)⟩⟩, ⟨.polynomial 81, [100, 91, 61, 94, 17], ⟨137, true, (68483/500000)⟩⟩, ⟨.polynomial 14, [104, 12, 103, 55, 42], ⟨456, true, (70101/500000)⟩⟩, ⟨.polynomial 91, [93, 7, 34, 106, 1, 105, 31], ⟨136, true, (148263/1000000)⟩⟩, ⟨.polynomial 22, [14, 6, 93, 21, 13, 106, 82], ⟨568, true, (123621/1000000)⟩⟩]
def state34 : List Endpoint := [⟨568, true, (123621/1000000)⟩, ⟨136, true, (148263/1000000)⟩, ⟨456, true, (70101/500000)⟩, ⟨137, true, (68483/500000)⟩, ⟨127, true, (29541/200000)⟩, ⟨589, true, (150603/1000000)⟩, ⟨489, true, (156281/1000000)⟩, ⟨248, true, (121641/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 92, [99, 31, 23, 107, 60, 106, 44], ⟨45, true, (191759/1000000)⟩⟩, ⟨.polynomial 82, [58, 48, 19, 108, 104, 33, 78], ⟨268, true, (10443/100000)⟩⟩, ⟨.polynomial 25, [60, 107, 97, 22, 100, 58, 81], ⟨467, true, (39211/250000)⟩⟩, ⟨.polynomial 26, [101, 22, 96, 23, 60, 108, 82], ⟨478, true, (206539/1000000)⟩⟩, ⟨.polynomial 83, [3, 7, 56, 76, 118, 108, 79], ⟨47, true, (37467/250000)⟩⟩, ⟨.polynomial 27, [17, 107, 115, 52, 30, 44, 83], ⟨36, true, (140617/1000000)⟩⟩, ⟨.polynomial 33, [123, 101, 121, 42, 78, 41, 81], ⟨67, true, (27503/200000)⟩⟩, ⟨.polynomial 93, [16, 99, 111, 112, 18, 68, 90], ⟨379, true, (20899/200000)⟩⟩]
def state35 : List Endpoint := [⟨379, true, (20899/200000)⟩, ⟨67, true, (27503/200000)⟩, ⟨36, true, (140617/1000000)⟩, ⟨47, true, (37467/250000)⟩, ⟨478, true, (206539/1000000)⟩, ⟨467, true, (39211/250000)⟩, ⟨268, true, (10443/100000)⟩, ⟨45, true, (191759/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨379, true, (20899/200000)⟩, ⟨67, true, (27503/200000)⟩, ⟨36, true, (140617/1000000)⟩, ⟨47, true, (37467/250000)⟩, ⟨478, true, (206539/1000000)⟩, ⟨467, true, (39211/250000)⟩, ⟨268, true, (10443/100000)⟩, ⟨45, true, (191759/1000000)⟩, ⟨568, true, (123621/1000000)⟩, ⟨136, true, (148263/1000000)⟩, ⟨456, true, (70101/500000)⟩, ⟨137, true, (68483/500000)⟩, ⟨127, true, (29541/200000)⟩, ⟨589, true, (150603/1000000)⟩, ⟨489, true, (156281/1000000)⟩, ⟨346, true, (115539/1000000)⟩, ⟨234, true, (109027/1000000)⟩, ⟨239, true, (27877/200000)⟩, ⟨123, true, (114917/1000000)⟩, ⟨28, true, (135099/1000000)⟩, ⟨169, true, (291707/1000000)⟩, ⟨158, true, (402533/1000000)⟩, ⟨156, true, (6729/20000)⟩, ⟨378, true, (161039/500000)⟩, ⟨146, false, (570851/1000000)⟩, ⟨245, true, (322491/1000000)⟩, ⟨59, true, (7629/25000)⟩, ⟨29, true, (339507/1000000)⟩, ⟨24, true, (42611/125000)⟩, ⟨27, true, (153507/1000000)⟩, ⟨469, true, (939/5000)⟩, ⟨267, true, (25727/200000)⟩, ⟨126, true, (53161/250000)⟩, ⟨367, true, (25721/250000)⟩, ⟨69, true, (70691/200000)⟩, ⟨689, true, (71227/500000)⟩, ⟨579, true, (2979/25000)⟩, ⟨78, false, (568601/1000000)⟩, ⟨269, true, (31029/200000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 30, 31, 33, 34, 35, 37, 38, 40, 44, 46, 56, 59, 61, 64, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 36, [25, 61, 70, 74, 77, 36, 50], ⟨479, true, (29589/200000)⟩⟩, ⟨.polynomial 39, [4, 81, 0], ⟨49, true, (390813/1000000)⟩⟩, ⟨.polynomial 84, [3, 83, 62], ⟨78, true, (64703/200000)⟩⟩, ⟨.polynomial 42, [79, 78, 13], ⟨245, true, (163101/500000)⟩⟩, ⟨.polynomial 43, [56, 16, 71], ⟨247, false, (63579/100000)⟩⟩, ⟨.polynomial 45, [80, 11, 13], ⟨258, true, (321051/1000000)⟩⟩, ⟨.polynomial 46, [18, 80, 67], ⟨129, true, (66741/200000)⟩⟩, ⟨.polynomial 47, [13, 45, 42], ⟨289, true, (402029/1000000)⟩⟩]
def state36 : List Endpoint := [⟨289, true, (402029/1000000)⟩, ⟨129, true, (66741/200000)⟩, ⟨258, true, (321051/1000000)⟩, ⟨247, false, (63579/100000)⟩, ⟨245, true, (163101/500000)⟩, ⟨78, true, (64703/200000)⟩, ⟨49, true, (390813/1000000)⟩, ⟨479, true, (29589/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 48, [54, 19, 75], ⟨347, false, (646529/1000000)⟩⟩, ⟨.polynomial 94, [24, 42, 14], ⟨347, true, (375267/1000000)⟩⟩, ⟨.polynomial 95, [25, 81, 40], ⟨349, true, (396339/1000000)⟩⟩, ⟨.polynomial 50, [78, 16, 75], ⟨146, true, (85711/250000)⟩⟩, ⟨.polynomial 51, [79, 16, 74], ⟨148, true, (392539/1000000)⟩⟩, ⟨.polynomial 86, [47, 72], ⟨269, true, (31321/200000)⟩⟩, ⟨.polynomial 53, [37, 51], ⟨38, true, (143061/1000000)⟩⟩, ⟨.polynomial 87, [35, 39], ⟨149, true, (128929/1000000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (128929/1000000)⟩, ⟨38, true, (143061/1000000)⟩, ⟨269, true, (31321/200000)⟩, ⟨148, true, (392539/1000000)⟩, ⟨146, true, (85711/250000)⟩, ⟨349, true, (396339/1000000)⟩, ⟨347, true, (375267/1000000)⟩, ⟨347, false, (646529/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [75, 90, 96, 45, 35, 69], ⟨78, false, (568297/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [76, 91, 97, 46, 24, 13, 85], ⟨457, true, (73593/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [77, 92, 98, 47, 97, 10], ⟨789, true, (178907/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [74, 86, 101, 22, 45, 87, 84], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [74, 86, 102, 103, 48, 16, 97], ⟨247, true, (190049/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [4, 81, 102, 22, 19, 20, 35], ⟨469, true, (94853/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [5, 82, 103, 23, 48, 2, 35], ⟨569, true, (9827/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 83, 104, 24, 102, 4], ⟨689, true, (2232/15625)⟩⟩]
def state38 : List Endpoint := [⟨689, true, (2232/15625)⟩, ⟨569, true, (9827/62500)⟩, ⟨469, true, (94853/500000)⟩, ⟨247, true, (190049/500000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨789, true, (178907/1000000)⟩, ⟨457, true, (73593/500000)⟩, ⟨78, false, (568297/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [77, 0, 58, 105, 112, 102, 41], ⟨236, true, (97921/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [78, 6, 105, 22, 113, 103, 42], ⟨237, true, (2753/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [78, 14, 58, 102, 78], ⟨126, false, (440651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [79, 15, 59, 103, 78, 20], ⟨269, false, (405243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [80, 16, 60, 104, 44, 101], ⟨346, true, (58141/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [81, 17, 61, 105, 25, 99], ⟨456, true, (140699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [82, 18, 62, 106, 80, 70], ⟨156, false, (155221/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [83, 19, 63, 107, 79, 73], ⟨169, false, (470917/1000000)⟩⟩]
def state39 : List Endpoint := [⟨169, false, (470917/1000000)⟩, ⟨156, false, (155221/250000)⟩, ⟨456, true, (140699/1000000)⟩, ⟨346, true, (58141/500000)⟩, ⟨269, false, (405243/1000000)⟩, ⟨126, false, (440651/1000000)⟩, ⟨237, true, (2753/25000)⟩, ⟨236, true, (97921/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [27, 37, 63, 108, 110, 104, 55], ⟨368, true, (31627/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [82, 41, 39, 108, 60, 59, 112], ⟨69, true, (354107/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [83, 42, 40, 109, 108, 14, 15], ⟨679, true, (13249/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [83, 96, 109, 47, 10, 44, 106], ⟨367, true, (25793/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [84, 97, 110, 48, 111, 58, 13], ⟨567, true, (15139/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [85, 98, 111, 49, 31, 58, 50], ⟨578, true, (221993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [84, 105, 49, 28, 54, 90], ⟨247, false, (7937/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [30, 44, 3, 10, 57, 116, 51], ⟨126, true, (213223/1000000)⟩⟩]
def state40 : List Endpoint := [⟨126, true, (213223/1000000)⟩, ⟨247, false, (7937/12500)⟩, ⟨578, true, (221993/1000000)⟩, ⟨567, true, (15139/100000)⟩, ⟨367, true, (25793/250000)⟩, ⟨679, true, (13249/125000)⟩, ⟨69, true, (354107/1000000)⟩, ⟨368, true, (31627/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨126, true, (213223/1000000)⟩, ⟨247, false, (7937/12500)⟩, ⟨578, true, (221993/1000000)⟩, ⟨567, true, (15139/100000)⟩, ⟨367, true, (25793/250000)⟩, ⟨679, true, (13249/125000)⟩, ⟨69, true, (354107/1000000)⟩, ⟨368, true, (31627/250000)⟩, ⟨169, false, (470917/1000000)⟩, ⟨156, false, (155221/250000)⟩, ⟨456, true, (140699/1000000)⟩, ⟨346, true, (58141/500000)⟩, ⟨269, false, (405243/1000000)⟩, ⟨126, false, (440651/1000000)⟩, ⟨237, true, (2753/25000)⟩, ⟨236, true, (97921/1000000)⟩, ⟨689, true, (2232/15625)⟩, ⟨469, true, (94853/500000)⟩, ⟨247, true, (190049/500000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨457, true, (73593/500000)⟩, ⟨149, true, (128929/1000000)⟩, ⟨38, true, (143061/1000000)⟩, ⟨269, true, (31321/200000)⟩, ⟨148, true, (392539/1000000)⟩, ⟨146, true, (85711/250000)⟩, ⟨349, true, (396339/1000000)⟩, ⟨49, true, (390813/1000000)⟩, ⟨479, true, (29589/200000)⟩, ⟨379, true, (20899/200000)⟩, ⟨36, true, (140617/1000000)⟩, ⟨268, true, (10443/100000)⟩, ⟨136, true, (148263/1000000)⟩, ⟨489, true, (156281/1000000)⟩, ⟨234, true, (109027/1000000)⟩, ⟨29, true, (339507/1000000)⟩, ⟨24, true, (42611/125000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 38, 39, 40, 42, 46, 49, 54, 56, 67, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [43, 17, 69, 11, 86, 36, 35], ⟨26, true, (155647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [44, 18, 70, 12, 15, 19, 73], ⟨267, true, (32319/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [39, 60, 9, 6, 28, 30, 35], ⟨469, true, (95263/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 65, 6, 67, 87, 42, 33], ⟨37, true, (233587/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [12, 9, 63, 66, 89, 3, 39], ⟨27, true, (154053/1000000)⟩⟩, ⟨.polynomial 62, [4, 88, 79], ⟨24, true, (341647/1000000)⟩⟩, ⟨.polynomial 63, [1, 84, 78], ⟨29, true, (340053/1000000)⟩⟩, ⟨.polynomial 64, [3, 85, 36], ⟨39, true, (215541/500000)⟩⟩]
def state41 : List Endpoint := [⟨39, true, (215541/500000)⟩, ⟨29, true, (340053/1000000)⟩, ⟨24, true, (341647/1000000)⟩, ⟨27, true, (154053/1000000)⟩, ⟨37, true, (233587/1000000)⟩, ⟨469, true, (95263/500000)⟩, ⟨267, true, (32319/250000)⟩, ⟨26, true, (155647/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 65, [89, 86, 27], ⟨59, true, (305203/1000000)⟩⟩, ⟨.polynomial 67, [83, 82, 19], ⟨245, true, (326699/1000000)⟩⟩, ⟨.polynomial 0, [60, 84, 10], ⟨146, false, (17821/31250)⟩⟩, ⟨.polynomial 89, [85, 34, 8], ⟨249, true, (440131/1000000)⟩⟩, ⟨.polynomial 96, [43, 35, 28], ⟨289, true, (403883/1000000)⟩⟩, ⟨.polynomial 69, [45, 20, 74], ⟨138, true, (367771/1000000)⟩⟩, ⟨.polynomial 71, [18, 21, 72], ⟨378, true, (8067/25000)⟩⟩, ⟨.polynomial 72, [22, 84, 31], ⟨389, true, (90589/250000)⟩⟩]
def state42 : List Endpoint := [⟨389, true, (90589/250000)⟩, ⟨378, true, (8067/25000)⟩, ⟨138, true, (367771/1000000)⟩, ⟨289, true, (403883/1000000)⟩, ⟨249, true, (440131/1000000)⟩, ⟨146, false, (17821/31250)⟩, ⟨245, true, (326699/1000000)⟩, ⟨59, true, (305203/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 73, [80, 19, 78], ⟨156, true, (33739/100000)⟩⟩, ⟨.polynomial 74, [81, 19, 77], ⟨158, true, (407993/1000000)⟩⟩, ⟨.polynomial 75, [80, 77, 23], ⟨169, true, (36499/125000)⟩⟩, ⟨.polynomial 4, [105, 96, 12, 41, 73], ⟨28, true, (135803/1000000)⟩⟩, ⟨.polynomial 76, [106, 91, 59, 54, 76], ⟨123, true, (57459/500000)⟩⟩, ⟨.polynomial 77, [107, 5, 13, 97, 76], ⟨239, true, (139783/1000000)⟩⟩, ⟨.polynomial 9, [1, 92, 98, 93, 63], ⟨234, true, (27257/250000)⟩⟩, ⟨.polynomial 90, [0, 48, 97, 94, 73], ⟨346, true, (116283/1000000)⟩⟩]
def state43 : List Endpoint := [⟨346, true, (116283/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨239, true, (139783/1000000)⟩, ⟨123, true, (57459/500000)⟩, ⟨28, true, (135803/1000000)⟩, ⟨169, true, (36499/125000)⟩, ⟨158, true, (407993/1000000)⟩, ⟨156, true, (33739/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 10, [1, 48, 99, 94, 68], ⟨248, true, (3827/31250)⟩⟩, ⟨.polynomial 78, [92, 46, 91, 49, 63], ⟨489, true, (31697/200000)⟩⟩, ⟨.polynomial 79, [93, 89, 92, 8, 64], ⟨589, true, (76131/500000)⟩⟩, ⟨.polynomial 80, [102, 89, 27, 92, 16], ⟨127, true, (147949/1000000)⟩⟩, ⟨.polynomial 81, [99, 90, 60, 93, 17], ⟨137, true, (34339/250000)⟩⟩, ⟨.polynomial 14, [103, 12, 102, 54, 42], ⟨456, true, (35891/250000)⟩⟩, ⟨.polynomial 91, [92, 7, 34, 105, 1, 104, 31], ⟨136, true, (37213/250000)⟩⟩, ⟨.polynomial 22, [14, 6, 92, 21, 13, 105, 81], ⟨568, true, (62547/500000)⟩⟩]
def state44 : List Endpoint := [⟨568, true, (62547/500000)⟩, ⟨136, true, (37213/250000)⟩, ⟨456, true, (35891/250000)⟩, ⟨137, true, (34339/250000)⟩, ⟨127, true, (147949/1000000)⟩, ⟨589, true, (76131/500000)⟩, ⟨489, true, (31697/200000)⟩, ⟨248, true, (3827/31250)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 92, [98, 31, 23, 106, 59, 105, 44], ⟨45, true, (195449/1000000)⟩⟩, ⟨.polynomial 82, [57, 48, 19, 107, 103, 33, 77], ⟨268, true, (211/2000)⟩⟩, ⟨.polynomial 25, [59, 106, 96, 22, 99, 57, 80], ⟨467, true, (158809/1000000)⟩⟩, ⟨.polynomial 26, [100, 22, 95, 23, 59, 107, 81], ⟨478, true, (52251/250000)⟩⟩, ⟨.polynomial 83, [3, 7, 56, 75, 117, 107, 78], ⟨47, true, (37779/250000)⟩⟩, ⟨.polynomial 27, [17, 106, 114, 52, 30, 44, 82], ⟨36, true, (141023/1000000)⟩⟩, ⟨.polynomial 97, [52, 59, 110, 109, 16, 103, 88], ⟨379, true, (52333/500000)⟩⟩, ⟨.polynomial 33, [123, 101, 121, 43, 78, 42, 81], ⟨67, true, (68953/500000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (68953/500000)⟩, ⟨379, true, (52333/500000)⟩, ⟨36, true, (141023/1000000)⟩, ⟨47, true, (37779/250000)⟩, ⟨478, true, (52251/250000)⟩, ⟨467, true, (158809/1000000)⟩, ⟨268, true, (211/2000)⟩, ⟨45, true, (195449/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨67, true, (68953/500000)⟩, ⟨379, true, (52333/500000)⟩, ⟨36, true, (141023/1000000)⟩, ⟨47, true, (37779/250000)⟩, ⟨478, true, (52251/250000)⟩, ⟨467, true, (158809/1000000)⟩, ⟨268, true, (211/2000)⟩, ⟨45, true, (195449/1000000)⟩, ⟨568, true, (62547/500000)⟩, ⟨136, true, (37213/250000)⟩, ⟨456, true, (35891/250000)⟩, ⟨137, true, (34339/250000)⟩, ⟨127, true, (147949/1000000)⟩, ⟨589, true, (76131/500000)⟩, ⟨489, true, (31697/200000)⟩, ⟨346, true, (116283/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨239, true, (139783/1000000)⟩, ⟨123, true, (57459/500000)⟩, ⟨28, true, (135803/1000000)⟩, ⟨169, true, (36499/125000)⟩, ⟨158, true, (407993/1000000)⟩, ⟨156, true, (33739/100000)⟩, ⟨378, true, (8067/25000)⟩, ⟨146, false, (17821/31250)⟩, ⟨245, true, (326699/1000000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨29, true, (340053/1000000)⟩, ⟨24, true, (341647/1000000)⟩, ⟨27, true, (154053/1000000)⟩, ⟨469, true, (95263/500000)⟩, ⟨267, true, (32319/250000)⟩, ⟨126, true, (213223/1000000)⟩, ⟨247, false, (7937/12500)⟩, ⟨367, true, (25793/250000)⟩, ⟨69, true, (354107/1000000)⟩, ⟨269, false, (405243/1000000)⟩, ⟨689, true, (2232/15625)⟩, ⟨579, true, (119203/1000000)⟩, ⟨269, true, (31321/200000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 30, 31, 33, 34, 35, 37, 38, 40, 41, 44, 46, 52, 56, 59, 63, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 98, [87, 37, 77, 35, 19, 70, 36], ⟨38, true, (36303/250000)⟩⟩, ⟨.polynomial 36, [26, 61, 70, 74, 77, 39, 51], ⟨479, true, (74223/500000)⟩⟩, ⟨.polynomial 39, [5, 81, 0], ⟨49, true, (196281/500000)⟩⟩, ⟨.polynomial 84, [3, 83, 62], ⟨78, true, (161953/500000)⟩⟩, ⟨.polynomial 42, [79, 78, 14], ⟨245, true, (82391/250000)⟩⟩, ⟨.polynomial 45, [79, 11, 13], ⟨258, true, (161797/500000)⟩⟩, ⟨.polynomial 46, [18, 79, 66], ⟨129, true, (333949/1000000)⟩⟩, ⟨.polynomial 47, [13, 46, 44], ⟨289, true, (404953/1000000)⟩⟩]
def state46 : List Endpoint := [⟨289, true, (404953/1000000)⟩, ⟨129, true, (333949/1000000)⟩, ⟨258, true, (161797/500000)⟩, ⟨245, true, (82391/250000)⟩, ⟨78, true, (161953/500000)⟩, ⟨49, true, (196281/500000)⟩, ⟨479, true, (74223/500000)⟩, ⟨38, true, (36303/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 48, [54, 19, 74], ⟨347, false, (646139/1000000)⟩⟩, ⟨.polynomial 94, [24, 43, 14], ⟨347, true, (47283/125000)⟩⟩, ⟨.polynomial 95, [25, 80, 40], ⟨349, true, (399809/1000000)⟩⟩, ⟨.polynomial 50, [77, 16, 74], ⟨146, true, (344809/1000000)⟩⟩, ⟨.polynomial 51, [78, 16, 73], ⟨148, true, (98751/250000)⟩⟩, ⟨.polynomial 86, [48, 71], ⟨269, true, (78447/500000)⟩⟩, ⟨.polynomial 87, [34, 38], ⟨149, true, (6461/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [73, 88, 94, 44, 34, 68], ⟨78, false, (568183/1000000)⟩⟩]
def state47 : List Endpoint := [⟨78, false, (568183/1000000)⟩, ⟨149, true, (6461/50000)⟩, ⟨269, true, (78447/500000)⟩, ⟨148, true, (98751/250000)⟩, ⟨146, true, (344809/1000000)⟩, ⟨349, true, (399809/1000000)⟩, ⟨347, true, (47283/125000)⟩, ⟨347, false, (646139/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [74, 89, 95, 45, 23, 11, 83], ⟨457, true, (148337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [75, 90, 96, 46, 95, 9], ⟨789, true, (22423/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [73, 84, 99, 21, 44, 85, 82], ⟨579, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [73, 84, 100, 101, 47, 14, 95], ⟨247, true, (382619/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [4, 79, 100, 20, 17, 18, 34], ⟨469, true, (190839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [5, 80, 101, 21, 47, 2, 34], ⟨569, true, (78837/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 81, 102, 22, 100, 4], ⟨689, true, (28591/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [76, 0, 58, 103, 110, 100, 40], ⟨236, true, (97963/1000000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (97963/1000000)⟩, ⟨689, true, (28591/200000)⟩, ⟨569, true, (78837/500000)⟩, ⟨469, true, (190839/1000000)⟩, ⟨247, true, (382619/1000000)⟩, ⟨579, true, (14901/125000)⟩, ⟨789, true, (22423/125000)⟩, ⟨457, true, (148337/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [77, 6, 103, 20, 111, 101, 41], ⟨237, true, (6893/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [77, 13, 57, 100, 77], ⟨126, false, (219343/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [78, 14, 58, 101, 77, 19], ⟨269, false, (100813/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [79, 15, 59, 102, 43, 99], ⟨346, true, (116527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [80, 16, 60, 103, 78, 69], ⟨156, false, (620531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [81, 17, 61, 104, 77, 72], ⟨169, false, (23543/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 35, 61, 105, 107, 101, 53], ⟨368, true, (1583/12500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [80, 39, 37, 105, 58, 57, 109], ⟨69, true, (177141/500000)⟩⟩]
def state49 : List Endpoint := [⟨69, true, (177141/500000)⟩, ⟨368, true, (1583/12500)⟩, ⟨169, false, (23543/50000)⟩, ⟨156, false, (620531/1000000)⟩, ⟨346, true, (116527/1000000)⟩, ⟨269, false, (100813/250000)⟩, ⟨126, false, (219343/500000)⟩, ⟨237, true, (6893/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [81, 40, 38, 106, 105, 13, 14], ⟨679, true, (663/6250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [81, 93, 106, 45, 9, 42, 103], ⟨367, true, (103279/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [82, 94, 107, 46, 108, 56, 12], ⟨567, true, (151697/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [83, 95, 108, 47, 29, 56, 48], ⟨578, true, (56111/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [82, 102, 47, 26, 52, 88], ⟨247, false, (63457/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [28, 42, 3, 9, 55, 113, 49], ⟨126, true, (42687/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [83, 17, 108, 10, 125, 66, 65], ⟨26, true, (77941/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [84, 18, 109, 11, 14, 19, 112], ⟨267, true, (64811/500000)⟩⟩]
def state50 : List Endpoint := [⟨267, true, (64811/500000)⟩, ⟨26, true, (77941/500000)⟩, ⟨126, true, (42687/200000)⟩, ⟨247, false, (63457/100000)⟩, ⟨578, true, (56111/250000)⟩, ⟨567, true, (151697/1000000)⟩, ⟨367, true, (103279/1000000)⟩, ⟨679, true, (663/6250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨267, true, (64811/500000)⟩, ⟨26, true, (77941/500000)⟩, ⟨126, true, (42687/200000)⟩, ⟨247, false, (63457/100000)⟩, ⟨578, true, (56111/250000)⟩, ⟨567, true, (151697/1000000)⟩, ⟨367, true, (103279/1000000)⟩, ⟨679, true, (663/6250)⟩, ⟨69, true, (177141/500000)⟩, ⟨368, true, (1583/12500)⟩, ⟨169, false, (23543/50000)⟩, ⟨156, false, (620531/1000000)⟩, ⟨346, true, (116527/1000000)⟩, ⟨269, false, (100813/250000)⟩, ⟨126, false, (219343/500000)⟩, ⟨237, true, (6893/62500)⟩, ⟨236, true, (97963/1000000)⟩, ⟨689, true, (28591/200000)⟩, ⟨579, true, (14901/125000)⟩, ⟨457, true, (148337/1000000)⟩, ⟨149, true, (6461/50000)⟩, ⟨269, true, (78447/500000)⟩, ⟨148, true, (98751/250000)⟩, ⟨146, true, (344809/1000000)⟩, ⟨349, true, (399809/1000000)⟩, ⟨245, true, (82391/250000)⟩, ⟨49, true, (196281/500000)⟩, ⟨479, true, (74223/500000)⟩, ⟨38, true, (36303/250000)⟩, ⟨379, true, (52333/500000)⟩, ⟨36, true, (141023/1000000)⟩, ⟨268, true, (211/2000)⟩, ⟨136, true, (37213/250000)⟩, ⟨489, true, (31697/200000)⟩, ⟨234, true, (27257/250000)⟩, ⟨123, true, (57459/500000)⟩, ⟨29, true, (340053/1000000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 23, 25, 26, 27, 28, 29, 35, 37, 38, 39, 41, 42, 46, 49, 54, 56, 58, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [37, 56, 9, 6, 24, 27, 33], ⟨469, true, (191831/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 61, 6, 63, 83, 40, 31], ⟨37, true, (116977/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [12, 9, 59, 62, 85, 3, 38], ⟨27, true, (30843/200000)⟩⟩, ⟨.polynomial 62, [4, 84, 75], ⟨24, true, (170941/500000)⟩⟩, ⟨.polynomial 63, [1, 80, 74], ⟨29, true, (68043/200000)⟩⟩, ⟨.polynomial 64, [3, 81, 34], ⟨39, true, (21581/50000)⟩⟩, ⟨.polynomial 65, [85, 82, 24], ⟨59, true, (38151/125000)⟩⟩, ⟨.polynomial 0, [56, 79, 9], ⟨146, false, (28503/50000)⟩⟩]
def state51 : List Endpoint := [⟨146, false, (28503/50000)⟩, ⟨59, true, (38151/125000)⟩, ⟨39, true, (21581/50000)⟩, ⟨29, true, (68043/200000)⟩, ⟨24, true, (170941/500000)⟩, ⟨27, true, (30843/200000)⟩, ⟨37, true, (116977/500000)⟩, ⟨469, true, (191831/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 89, [80, 29, 7], ⟨249, true, (17669/40000)⟩⟩, ⟨.polynomial 96, [40, 30, 26], ⟨289, true, (405349/1000000)⟩⟩, ⟨.polynomial 99, [22, 77, 9], ⟨349, true, (200679/500000)⟩⟩, ⟨.polynomial 69, [43, 20, 70], ⟨138, true, (92123/250000)⟩⟩, ⟨.polynomial 71, [18, 21, 68], ⟨378, true, (322919/1000000)⟩⟩, ⟨.polynomial 72, [22, 80, 30], ⟨389, true, (72519/200000)⟩⟩, ⟨.polynomial 73, [76, 19, 74], ⟨156, true, (337697/1000000)⟩⟩, ⟨.polynomial 74, [77, 19, 73], ⟨158, true, (102611/250000)⟩⟩]
def state52 : List Endpoint := [⟨158, true, (102611/250000)⟩, ⟨156, true, (337697/1000000)⟩, ⟨389, true, (72519/200000)⟩, ⟨378, true, (322919/1000000)⟩, ⟨138, true, (92123/250000)⟩, ⟨349, true, (200679/500000)⟩, ⟨289, true, (405349/1000000)⟩, ⟨249, true, (17669/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 75, [76, 73, 23], ⟨169, true, (3651/12500)⟩⟩, ⟨.polynomial 4, [101, 92, 12, 45, 70], ⟨28, true, (136709/1000000)⟩⟩, ⟨.polynomial 77, [102, 4, 12, 92, 72], ⟨239, true, (1749/12500)⟩⟩, ⟨.polynomial 10, [53, 41, 92, 87, 62], ⟨248, true, (122771/1000000)⟩⟩, ⟨.polynomial 78, [85, 40, 84, 42, 58], ⟨489, true, (79661/500000)⟩⟩, ⟨.polynomial 79, [86, 82, 85, 5, 59], ⟨589, true, (153007/1000000)⟩⟩, ⟨.polynomial 80, [95, 82, 24, 85, 14], ⟨127, true, (148039/1000000)⟩⟩, ⟨.polynomial 81, [92, 83, 55, 86, 15], ⟨137, true, (137503/1000000)⟩⟩]
def state53 : List Endpoint := [⟨137, true, (137503/1000000)⟩, ⟨127, true, (148039/1000000)⟩, ⟨589, true, (153007/1000000)⟩, ⟨489, true, (79661/500000)⟩, ⟨248, true, (122771/1000000)⟩, ⟨239, true, (1749/12500)⟩, ⟨28, true, (136709/1000000)⟩, ⟨169, true, (3651/12500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 14, [96, 9, 95, 47, 38], ⟨456, true, (144689/1000000)⟩⟩, ⟨.polynomial 91, [85, 59, 31, 98, 1, 97, 28], ⟨136, true, (74541/500000)⟩⟩, ⟨.polynomial 22, [11, 6, 85, 51, 10, 98, 75], ⟨568, true, (125819/1000000)⟩⟩, ⟨.polynomial 92, [91, 28, 20, 99, 53, 98, 40], ⟨45, true, (196873/1000000)⟩⟩, ⟨.polynomial 82, [50, 44, 16, 100, 96, 30, 71], ⟨268, true, (105893/1000000)⟩⟩, ⟨.polynomial 25, [52, 99, 89, 20, 92, 50, 74], ⟨467, true, (159459/1000000)⟩⟩, ⟨.polynomial 26, [93, 20, 88, 21, 52, 100, 75], ⟨478, true, (209937/1000000)⟩⟩, ⟨.polynomial 83, [3, 7, 50, 70, 110, 100, 72], ⟨47, true, (151739/1000000)⟩⟩]
def state54 : List Endpoint := [⟨47, true, (151739/1000000)⟩, ⟨478, true, (209937/1000000)⟩, ⟨467, true, (159459/1000000)⟩, ⟨268, true, (105893/1000000)⟩, ⟨45, true, (196873/1000000)⟩, ⟨568, true, (125819/1000000)⟩, ⟨136, true, (74541/500000)⟩, ⟨456, true, (144689/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 27, [14, 99, 107, 48, 27, 41, 76], ⟨36, true, (141227/1000000)⟩⟩, ⟨.polynomial 97, [48, 53, 103, 102, 14, 96, 82], ⟨379, true, (52371/500000)⟩⟩, ⟨.polynomial 33, [116, 94, 114, 40, 73, 39, 75], ⟨67, true, (69019/500000)⟩⟩, ⟨.polynomial 98, [119, 52, 109, 43, 17, 102, 48], ⟨38, true, (146203/1000000)⟩⟩, ⟨.polynomial 36, [61, 93, 102, 106, 109, 54, 83], ⟨479, true, (4649/31250)⟩⟩, ⟨.polynomial 84, [2, 114, 93], ⟨78, true, (162019/500000)⟩⟩, ⟨.polynomial 42, [110, 109, 13], ⟨245, true, (330689/1000000)⟩⟩, ⟨.polynomial 45, [110, 10, 12], ⟨258, true, (40589/125000)⟩⟩]
def state55 : List Endpoint := [⟨258, true, (40589/125000)⟩, ⟨245, true, (330689/1000000)⟩, ⟨78, true, (162019/500000)⟩, ⟨479, true, (4649/31250)⟩, ⟨38, true, (146203/1000000)⟩, ⟨67, true, (69019/500000)⟩, ⟨379, true, (52371/500000)⟩, ⟨36, true, (141227/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨258, true, (40589/125000)⟩, ⟨245, true, (330689/1000000)⟩, ⟨78, true, (162019/500000)⟩, ⟨479, true, (4649/31250)⟩, ⟨38, true, (146203/1000000)⟩, ⟨67, true, (69019/500000)⟩, ⟨379, true, (52371/500000)⟩, ⟨36, true, (141227/1000000)⟩, ⟨47, true, (151739/1000000)⟩, ⟨478, true, (209937/1000000)⟩, ⟨467, true, (159459/1000000)⟩, ⟨268, true, (105893/1000000)⟩, ⟨568, true, (125819/1000000)⟩, ⟨136, true, (74541/500000)⟩, ⟨137, true, (137503/1000000)⟩, ⟨127, true, (148039/1000000)⟩, ⟨589, true, (153007/1000000)⟩, ⟨489, true, (79661/500000)⟩, ⟨239, true, (1749/12500)⟩, ⟨28, true, (136709/1000000)⟩, ⟨169, true, (3651/12500)⟩, ⟨158, true, (102611/250000)⟩, ⟨156, true, (337697/1000000)⟩, ⟨378, true, (322919/1000000)⟩, ⟨349, true, (200679/500000)⟩, ⟨146, false, (28503/50000)⟩, ⟨59, true, (38151/125000)⟩, ⟨29, true, (68043/200000)⟩, ⟨24, true, (170941/500000)⟩, ⟨27, true, (30843/200000)⟩, ⟨469, true, (191831/1000000)⟩, ⟨267, true, (64811/500000)⟩, ⟨126, true, (42687/200000)⟩, ⟨247, false, (63457/100000)⟩, ⟨367, true, (103279/1000000)⟩, ⟨69, true, (177141/500000)⟩, ⟨346, true, (116527/1000000)⟩, ⟨689, true, (28591/200000)⟩, ⟨269, true, (78447/500000)⟩, ⟨234, true, (27257/250000)⟩, ⟨123, true, (57459/500000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 29, 32, 33, 35, 36, 37, 39, 40, 42, 43, 46, 48, 52, 57, 61, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 46, [15, 74, 61], ⟨129, true, (334039/1000000)⟩⟩, ⟨.polynomial 47, [12, 39, 38], ⟨289, true, (202871/500000)⟩⟩, ⟨.polynomial 48, [49, 16, 69], ⟨347, false, (80749/125000)⟩⟩, ⟨.polynomial 94, [39, 37, 13], ⟨347, true, (75853/200000)⟩⟩, ⟨.polynomial 50, [71, 14, 68], ⟨146, true, (345459/1000000)⟩⟩, ⟨.polynomial 51, [72, 14, 67], ⟨148, true, (395937/1000000)⟩⟩, ⟨.polynomial 86, [41, 65], ⟨269, true, (156971/1000000)⟩⟩, ⟨.polynomial 87, [27, 32], ⟨149, true, (3233/25000)⟩⟩]
def state56 : List Endpoint := [⟨149, true, (3233/25000)⟩, ⟨269, true, (156971/1000000)⟩, ⟨148, true, (395937/1000000)⟩, ⟨146, true, (345459/1000000)⟩, ⟨347, true, (75853/200000)⟩, ⟨347, false, (80749/125000)⟩, ⟨289, true, (202871/500000)⟩, ⟨129, true, (334039/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [67, 82, 88, 37, 27, 62], ⟨78, false, (113607/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [68, 83, 89, 38, 88, 7], ⟨789, true, (179513/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 77, 92, 18, 36, 78, 75], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 77, 93, 94, 39, 12, 88], ⟨247, true, (19173/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [3, 72, 93, 17, 38, 1, 28], ⟨569, true, (78937/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [4, 73, 94, 18, 92, 3], ⟨689, true, (143013/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [68, 0, 49, 95, 102, 92, 32], ⟨236, true, (48989/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [69, 5, 95, 17, 103, 93, 33], ⟨237, true, (55173/500000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (55173/500000)⟩, ⟨236, true, (48989/500000)⟩, ⟨689, true, (143013/1000000)⟩, ⟨569, true, (78937/500000)⟩, ⟨247, true, (19173/50000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨789, true, (179513/1000000)⟩, ⟨78, false, (113607/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [69, 11, 48, 92, 69], ⟨126, false, (109509/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [70, 12, 49, 93, 69, 16], ⟨269, false, (12581/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [71, 13, 50, 94, 57, 91], ⟨346, true, (1822/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [72, 14, 51, 95, 70, 61], ⟨156, false, (310201/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [73, 15, 52, 96, 69, 64], ⟨169, false, (11771/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 31, 52, 97, 99, 93, 44], ⟨368, true, (25339/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [72, 34, 33, 97, 49, 48, 101], ⟨69, true, (354341/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [73, 35, 34, 98, 97, 12, 13], ⟨679, true, (106107/1000000)⟩⟩]
def state58 : List Endpoint := [⟨679, true, (106107/1000000)⟩, ⟨69, true, (354341/1000000)⟩, ⟨368, true, (25339/200000)⟩, ⟨169, false, (11771/25000)⟩, ⟨156, false, (310201/500000)⟩, ⟨346, true, (1822/15625)⟩, ⟨269, false, (12581/31250)⟩, ⟨126, false, (109509/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [73, 85, 98, 39, 9, 37, 95], ⟨367, true, (2583/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [74, 86, 99, 40, 100, 47, 12], ⟨567, true, (151813/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [75, 87, 100, 41, 26, 47, 42], ⟨578, true, (225541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [74, 94, 41, 23, 66, 80], ⟨247, false, (634423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [25, 38, 3, 9, 68, 105, 43], ⟨126, true, (42703/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [75, 59, 100, 10, 117, 57, 56], ⟨26, true, (38989/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [76, 60, 101, 11, 14, 18, 104], ⟨267, true, (129751/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [72, 91, 9, 6, 55, 34, 48], ⟨469, true, (192451/1000000)⟩⟩]
def state59 : List Endpoint := [⟨469, true, (192451/1000000)⟩, ⟨267, true, (129751/1000000)⟩, ⟨26, true, (38989/250000)⟩, ⟨126, true, (42703/200000)⟩, ⟨247, false, (634423/1000000)⟩, ⟨578, true, (225541/1000000)⟩, ⟨567, true, (151813/1000000)⟩, ⟨367, true, (2583/25000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨469, true, (192451/1000000)⟩, ⟨267, true, (129751/1000000)⟩, ⟨26, true, (38989/250000)⟩, ⟨126, true, (42703/200000)⟩, ⟨247, false, (634423/1000000)⟩, ⟨578, true, (225541/1000000)⟩, ⟨567, true, (151813/1000000)⟩, ⟨367, true, (2583/25000)⟩, ⟨679, true, (106107/1000000)⟩, ⟨69, true, (354341/1000000)⟩, ⟨368, true, (25339/200000)⟩, ⟨169, false, (11771/25000)⟩, ⟨156, false, (310201/500000)⟩, ⟨346, true, (1822/15625)⟩, ⟨269, false, (12581/31250)⟩, ⟨126, false, (109509/250000)⟩, ⟨237, true, (55173/500000)⟩, ⟨236, true, (48989/500000)⟩, ⟨689, true, (143013/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨149, true, (3233/25000)⟩, ⟨269, true, (156971/1000000)⟩, ⟨148, true, (395937/1000000)⟩, ⟨146, true, (345459/1000000)⟩, ⟨245, true, (330689/1000000)⟩, ⟨38, true, (146203/1000000)⟩, ⟨379, true, (52371/500000)⟩, ⟨36, true, (141227/1000000)⟩, ⟨268, true, (105893/1000000)⟩, ⟨136, true, (74541/500000)⟩, ⟨29, true, (68043/200000)⟩, ⟨234, true, (27257/250000)⟩, ⟨123, true, (57459/500000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 24, 25, 26, 27, 33, 36, 38, 39, 43, 45, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 55, 6, 57, 77, 35, 27], ⟨37, true, (234123/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [12, 9, 53, 56, 79, 3, 31], ⟨27, true, (19283/125000)⟩⟩, ⟨.polynomial 62, [4, 78, 69], ⟨24, true, (85489/250000)⟩⟩, ⟨.polynomial 63, [1, 74, 68], ⟨29, true, (42533/125000)⟩⟩, ⟨.polynomial 64, [3, 75, 30], ⟨39, true, (86373/200000)⟩⟩, ⟨.polynomial 65, [79, 76, 24], ⟨59, true, (305209/1000000)⟩⟩, ⟨.polynomial 0, [51, 73, 9], ⟨146, false, (28499/50000)⟩⟩, ⟨.polynomial 89, [74, 28, 7], ⟨249, true, (221211/500000)⟩⟩]
def state60 : List Endpoint := [⟨249, true, (221211/500000)⟩, ⟨146, false, (28499/50000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨39, true, (86373/200000)⟩, ⟨29, true, (42533/125000)⟩, ⟨24, true, (85489/250000)⟩, ⟨27, true, (19283/125000)⟩, ⟨37, true, (234123/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 96, [36, 29, 26], ⟨289, true, (405877/1000000)⟩⟩, ⟨.polynomial 99, [22, 71, 9], ⟨349, true, (402059/1000000)⟩⟩, ⟨.polynomial 69, [39, 20, 64], ⟨138, true, (368777/1000000)⟩⟩, ⟨.polynomial 71, [18, 21, 62], ⟨378, true, (64603/200000)⟩⟩, ⟨.polynomial 72, [22, 74, 30], ⟨389, true, (90677/250000)⟩⟩, ⟨.polynomial 73, [70, 19, 68], ⟨156, true, (337813/1000000)⟩⟩, ⟨.polynomial 74, [71, 19, 67], ⟨158, true, (411541/1000000)⟩⟩, ⟨.polynomial 75, [70, 67, 23], ⟨169, true, (292107/1000000)⟩⟩]
def state61 : List Endpoint := [⟨169, true, (292107/1000000)⟩, ⟨158, true, (411541/1000000)⟩, ⟨156, true, (337813/1000000)⟩, ⟨389, true, (90677/250000)⟩, ⟨378, true, (64603/200000)⟩, ⟨138, true, (368777/1000000)⟩, ⟨349, true, (402059/1000000)⟩, ⟨289, true, (405877/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 4, [95, 86, 12, 41, 64], ⟨28, true, (68561/500000)⟩⟩, ⟨.polynomial 77, [96, 4, 12, 86, 66], ⟨239, true, (139983/1000000)⟩⟩, ⟨.polynomial 10, [49, 40, 86, 81, 57], ⟨248, true, (122887/1000000)⟩⟩, ⟨.polynomial 78, [79, 39, 78, 41, 53], ⟨489, true, (39909/250000)⟩⟩, ⟨.polynomial 79, [80, 76, 79, 5, 54], ⟨589, true, (7667/50000)⟩⟩, ⟨.polynomial 80, [89, 76, 24, 79, 14], ⟨127, true, (148073/1000000)⟩⟩, ⟨.polynomial 81, [86, 77, 51, 80, 15], ⟨137, true, (3439/25000)⟩⟩, ⟨.polynomial 14, [90, 9, 89, 46, 38], ⟨456, true, (72533/500000)⟩⟩]
def state62 : List Endpoint := [⟨456, true, (72533/500000)⟩, ⟨137, true, (3439/25000)⟩, ⟨127, true, (148073/1000000)⟩, ⟨589, true, (7667/50000)⟩, ⟨489, true, (39909/250000)⟩, ⟨248, true, (122887/1000000)⟩, ⟨239, true, (139983/1000000)⟩, ⟨28, true, (68561/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 91, [79, 55, 31, 92, 1, 91, 28], ⟨136, true, (149169/1000000)⟩⟩, ⟨.polynomial 22, [11, 6, 79, 49, 10, 92, 70], ⟨568, true, (31529/250000)⟩⟩, ⟨.polynomial 82, [48, 43, 15, 93, 89, 29, 65], ⟨268, true, (106043/1000000)⟩⟩, ⟨.polynomial 25, [50, 92, 82, 19, 85, 48, 68], ⟨467, true, (1597/10000)⟩⟩, ⟨.polynomial 26, [86, 19, 81, 20, 50, 93, 69], ⟨478, true, (105151/500000)⟩⟩, ⟨.polynomial 27, [12, 91, 99, 46, 25, 39, 69], ⟨36, true, (141311/1000000)⟩⟩, ⟨.polynomial 97, [46, 50, 95, 94, 12, 88, 75], ⟨379, true, (10477/100000)⟩⟩, ⟨.polynomial 33, [108, 86, 106, 38, 66, 37, 68], ⟨67, true, (17261/125000)⟩⟩]
def state63 : List Endpoint := [⟨67, true, (17261/125000)⟩, ⟨379, true, (10477/100000)⟩, ⟨36, true, (141311/1000000)⟩, ⟨478, true, (105151/500000)⟩, ⟨467, true, (1597/10000)⟩, ⟨268, true, (106043/1000000)⟩, ⟨568, true, (31529/250000)⟩, ⟨136, true, (149169/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 98, [111, 50, 101, 41, 15, 94, 46], ⟨38, true, (29313/200000)⟩⟩, ⟨.polynomial 36, [57, 85, 94, 98, 101, 52, 76], ⟨479, true, (74447/500000)⟩⟩, ⟨.polynomial 84, [2, 106, 85], ⟨78, true, (40511/125000)⟩⟩, ⟨.polynomial 42, [102, 101, 11], ⟨245, true, (165533/500000)⟩⟩, ⟨.polynomial 45, [102, 9, 10], ⟨258, true, (325159/1000000)⟩⟩, ⟨.polynomial 46, [15, 102, 89], ⟨129, true, (334073/1000000)⟩⟩, ⟨.polynomial 47, [11, 59, 56], ⟨289, true, (406027/1000000)⟩⟩, ⟨.polynomial 48, [78, 16, 97], ⟨347, false, (129187/200000)⟩⟩]
def state64 : List Endpoint := [⟨347, false, (129187/200000)⟩, ⟨289, true, (406027/1000000)⟩, ⟨129, true, (334073/1000000)⟩, ⟨258, true, (325159/1000000)⟩, ⟨245, true, (165533/500000)⟩, ⟨78, true, (40511/125000)⟩, ⟨479, true, (74447/500000)⟩, ⟨38, true, (29313/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 94, [53, 47, 12], ⟨347, true, (94907/250000)⟩⟩, ⟨.polynomial 50, [99, 13, 96], ⟨146, true, (3457/10000)⟩⟩, ⟨.polynomial 51, [100, 13, 95], ⟨148, true, (198151/500000)⟩⟩, ⟨.polynomial 86, [52, 93], ⟨269, true, (156997/1000000)⟩⟩, ⟨.polynomial 87, [28, 37], ⟨149, true, (25871/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [95, 110, 116, 43, 28, 91], ⟨78, false, (567967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [96, 111, 117, 44, 116, 7], ⟨789, true, (4489/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [94, 104, 120, 121, 44, 11, 115], ⟨247, true, (191871/500000)⟩⟩]
def state65 : List Endpoint := [⟨247, true, (191871/500000)⟩, ⟨789, true, (4489/25000)⟩, ⟨78, false, (567967/1000000)⟩, ⟨149, true, (25871/200000)⟩, ⟨269, true, (156997/1000000)⟩, ⟨148, true, (198151/500000)⟩, ⟨146, true, (3457/10000)⟩, ⟨347, true, (94907/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨247, true, (191871/500000)⟩, ⟨789, true, (4489/25000)⟩, ⟨78, false, (567967/1000000)⟩, ⟨149, true, (25871/200000)⟩, ⟨269, true, (156997/1000000)⟩, ⟨148, true, (198151/500000)⟩, ⟨146, true, (3457/10000)⟩, ⟨347, true, (94907/250000)⟩, ⟨347, false, (129187/200000)⟩, ⟨129, true, (334073/1000000)⟩, ⟨258, true, (325159/1000000)⟩, ⟨245, true, (165533/500000)⟩, ⟨78, true, (40511/125000)⟩, ⟨479, true, (74447/500000)⟩, ⟨38, true, (29313/200000)⟩, ⟨67, true, (17261/125000)⟩, ⟨379, true, (10477/100000)⟩, ⟨36, true, (141311/1000000)⟩, ⟨467, true, (1597/10000)⟩, ⟨268, true, (106043/1000000)⟩, ⟨568, true, (31529/250000)⟩, ⟨136, true, (149169/1000000)⟩, ⟨137, true, (3439/25000)⟩, ⟨127, true, (148073/1000000)⟩, ⟨589, true, (7667/50000)⟩, ⟨489, true, (39909/250000)⟩, ⟨239, true, (139983/1000000)⟩, ⟨158, true, (411541/1000000)⟩, ⟨156, true, (337813/1000000)⟩, ⟨378, true, (64603/200000)⟩, ⟨349, true, (402059/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨29, true, (42533/125000)⟩, ⟨24, true, (85489/250000)⟩, ⟨469, true, (192451/1000000)⟩, ⟨267, true, (129751/1000000)⟩, ⟨126, true, (42703/200000)⟩, ⟨247, false, (634423/1000000)⟩, ⟨69, true, (354341/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨123, true, (57459/500000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 33, 34, 36, 38, 42, 44, 45, 48, 49, 51, 52, 57, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [2, 60, 81, 15, 31, 39, 24], ⟨569, true, (157963/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [3, 61, 82, 16, 80, 2], ⟨689, true, (71519/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 0, 40, 83, 90, 80, 28], ⟨236, true, (19597/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [58, 4, 83, 15, 91, 81, 29], ⟨237, true, (27593/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [58, 10, 40, 80, 58], ⟨126, false, (87559/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [59, 11, 41, 81, 58, 14], ⟨269, false, (100587/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [60, 12, 42, 82, 46, 79], ⟨346, true, (58319/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [61, 13, 43, 83, 59, 50], ⟨156, false, (310177/500000)⟩⟩]
def state66 : List Endpoint := [⟨156, false, (310177/500000)⟩, ⟨346, true, (58319/500000)⟩, ⟨269, false, (100587/250000)⟩, ⟨126, false, (87559/200000)⟩, ⟨237, true, (27593/250000)⟩, ⟨236, true, (19597/200000)⟩, ⟨689, true, (71519/500000)⟩, ⟨569, true, (157963/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [62, 14, 44, 84, 58, 53], ⟨169, false, (29427/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [46, 27, 44, 85, 87, 81, 38], ⟨368, true, (126717/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [61, 30, 29, 85, 42, 41, 89], ⟨69, true, (177181/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [62, 31, 30, 86, 85, 50, 12], ⟨679, true, (106117/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [62, 73, 86, 35, 9, 33, 83], ⟨367, true, (12917/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [63, 74, 87, 36, 88, 41, 12], ⟨567, true, (151861/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [64, 75, 88, 37, 24, 41, 38], ⟨578, true, (113011/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [63, 82, 37, 22, 55, 69], ⟨247, false, (317183/500000)⟩⟩]
def state67 : List Endpoint := [⟨247, false, (317183/500000)⟩, ⟨578, true, (113011/500000)⟩, ⟨567, true, (151861/1000000)⟩, ⟨367, true, (12917/125000)⟩, ⟨679, true, (106117/1000000)⟩, ⟨69, true, (177181/500000)⟩, ⟨368, true, (126717/1000000)⟩, ⟨169, false, (29427/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [24, 34, 3, 9, 57, 93, 39], ⟨126, true, (42709/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [64, 51, 88, 10, 105, 50, 49], ⟨26, true, (7799/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [65, 52, 89, 11, 14, 18, 92], ⟨267, true, (64901/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [61, 79, 9, 6, 49, 32, 44], ⟨469, true, (192707/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 84, 6, 86, 106, 64, 37], ⟨37, true, (234191/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [12, 9, 82, 85, 108, 3, 53], ⟨27, true, (3857/25000)⟩⟩, ⟨.polynomial 62, [4, 107, 98], ⟨24, true, (17099/50000)⟩⟩, ⟨.polynomial 63, [1, 103, 97], ⟨29, true, (8507/25000)⟩⟩]
def state68 : List Endpoint := [⟨29, true, (8507/25000)⟩, ⟨24, true, (17099/50000)⟩, ⟨27, true, (3857/25000)⟩, ⟨37, true, (234191/1000000)⟩, ⟨469, true, (192707/1000000)⟩, ⟨267, true, (64901/500000)⟩, ⟨26, true, (7799/50000)⟩, ⟨126, true, (42709/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨29, true, (8507/25000)⟩, ⟨24, true, (17099/50000)⟩, ⟨27, true, (3857/25000)⟩, ⟨37, true, (234191/1000000)⟩, ⟨469, true, (192707/1000000)⟩, ⟨267, true, (64901/500000)⟩, ⟨126, true, (42709/200000)⟩, ⟨247, false, (317183/500000)⟩, ⟨578, true, (113011/500000)⟩, ⟨567, true, (151861/1000000)⟩, ⟨367, true, (12917/125000)⟩, ⟨679, true, (106117/1000000)⟩, ⟨69, true, (177181/500000)⟩, ⟨368, true, (126717/1000000)⟩, ⟨346, true, (58319/500000)⟩, ⟨269, false, (100587/250000)⟩, ⟨126, false, (87559/200000)⟩, ⟨237, true, (27593/250000)⟩, ⟨236, true, (19597/200000)⟩, ⟨689, true, (71519/500000)⟩, ⟨149, true, (25871/200000)⟩, ⟨269, true, (156997/1000000)⟩, ⟨148, true, (198151/500000)⟩, ⟨146, true, (3457/10000)⟩, ⟨245, true, (165533/500000)⟩, ⟨38, true, (29313/200000)⟩, ⟨379, true, (10477/100000)⟩, ⟨268, true, (106043/1000000)⟩, ⟨136, true, (149169/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨123, true, (57459/500000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 27, 28, 29, 30, 35, 38, 40, 43, 45, 55, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 64, [3, 70, 26], ⟨39, true, (431961/1000000)⟩⟩, ⟨.polynomial 0, [45, 67, 7], ⟨146, false, (11399/20000)⟩⟩, ⟨.polynomial 89, [68, 23, 6], ⟨249, true, (27669/62500)⟩⟩, ⟨.polynomial 96, [30, 24, 22], ⟨289, true, (203039/500000)⟩⟩, ⟨.polynomial 99, [18, 65, 8], ⟨349, true, (80469/200000)⟩⟩, ⟨.polynomial 69, [33, 18, 58], ⟨138, true, (184443/500000)⟩⟩, ⟨.polynomial 71, [16, 19, 56], ⟨378, true, (323053/1000000)⟩⟩, ⟨.polynomial 72, [20, 68, 26], ⟨389, true, (72551/200000)⟩⟩]
def state69 : List Endpoint := [⟨389, true, (72551/200000)⟩, ⟨378, true, (323053/1000000)⟩, ⟨138, true, (184443/500000)⟩, ⟨349, true, (80469/200000)⟩, ⟨289, true, (203039/500000)⟩, ⟨249, true, (27669/62500)⟩, ⟨146, false, (11399/20000)⟩, ⟨39, true, (431961/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 73, [64, 17, 62], ⟨156, true, (337861/1000000)⟩⟩, ⟨.polynomial 74, [65, 17, 61], ⟨158, true, (206011/500000)⟩⟩, ⟨.polynomial 75, [64, 61, 21], ⟨169, true, (292117/1000000)⟩⟩, ⟨.polynomial 4, [89, 80, 11, 36, 58], ⟨28, true, (17159/125000)⟩⟩, ⟨.polynomial 77, [90, 4, 11, 80, 60], ⟨239, true, (140009/1000000)⟩⟩, ⟨.polynomial 10, [44, 35, 80, 75, 52], ⟨248, true, (30733/250000)⟩⟩, ⟨.polynomial 78, [73, 34, 72, 36, 48], ⟨489, true, (79879/500000)⟩⟩, ⟨.polynomial 79, [74, 70, 73, 5, 49], ⟨589, true, (153487/1000000)⟩⟩]
def state70 : List Endpoint := [⟨589, true, (153487/1000000)⟩, ⟨489, true, (79879/500000)⟩, ⟨248, true, (30733/250000)⟩, ⟨239, true, (140009/1000000)⟩, ⟨28, true, (17159/125000)⟩, ⟨169, true, (292117/1000000)⟩, ⟨158, true, (206011/500000)⟩, ⟨156, true, (337861/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 80, [83, 70, 22, 73, 14], ⟨127, true, (74043/500000)⟩⟩, ⟨.polynomial 81, [80, 71, 45, 74, 15], ⟨137, true, (137581/1000000)⟩⟩, ⟨.polynomial 14, [84, 9, 83, 41, 34], ⟨456, true, (145207/1000000)⟩⟩, ⟨.polynomial 91, [73, 50, 29, 86, 1, 85, 26], ⟨136, true, (149203/1000000)⟩⟩, ⟨.polynomial 22, [11, 6, 73, 44, 10, 86, 64], ⟨568, true, (126231/1000000)⟩⟩, ⟨.polynomial 82, [43, 39, 15, 87, 83, 27, 60], ⟨268, true, (106101/1000000)⟩⟩, ⟨.polynomial 25, [45, 86, 76, 19, 79, 43, 63], ⟨467, true, (159793/1000000)⟩⟩, ⟨.polynomial 26, [80, 19, 75, 20, 45, 87, 64], ⟨478, true, (42089/200000)⟩⟩]
def state71 : List Endpoint := [⟨478, true, (42089/200000)⟩, ⟨467, true, (159793/1000000)⟩, ⟨268, true, (106101/1000000)⟩, ⟨568, true, (126231/1000000)⟩, ⟨136, true, (149203/1000000)⟩, ⟨456, true, (145207/1000000)⟩, ⟨137, true, (137581/1000000)⟩, ⟨127, true, (74043/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 27, [12, 85, 93, 42, 24, 37, 64], ⟨36, true, (141343/1000000)⟩⟩, ⟨.polynomial 97, [42, 45, 89, 88, 12, 82, 69], ⟨379, true, (104781/1000000)⟩⟩, ⟨.polynomial 33, [102, 80, 100, 36, 61, 35, 63], ⟨67, true, (34527/250000)⟩⟩, ⟨.polynomial 98, [105, 46, 95, 39, 15, 88, 42], ⟨38, true, (1467/10000)⟩⟩, ⟨.polynomial 36, [52, 79, 88, 92, 95, 58, 71], ⟨479, true, (29787/200000)⟩⟩, ⟨.polynomial 84, [2, 100, 79], ⟨78, true, (81027/250000)⟩⟩, ⟨.polynomial 42, [96, 95, 11], ⟨245, true, (331207/1000000)⟩⟩, ⟨.polynomial 45, [96, 9, 10], ⟨258, true, (81333/250000)⟩⟩]
def state72 : List Endpoint := [⟨258, true, (81333/250000)⟩, ⟨245, true, (331207/1000000)⟩, ⟨78, true, (81027/250000)⟩, ⟨479, true, (29787/200000)⟩, ⟨38, true, (1467/10000)⟩, ⟨67, true, (34527/250000)⟩, ⟨379, true, (104781/1000000)⟩, ⟨36, true, (141343/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 47, [10, 53, 51], ⟨289, true, (50767/125000)⟩⟩, ⟨.polynomial 48, [72, 15, 90], ⟨347, false, (322957/500000)⟩⟩, ⟨.polynomial 94, [48, 44, 11], ⟨347, true, (379767/1000000)⟩⟩, ⟨.polynomial 50, [92, 12, 89], ⟨146, true, (345793/1000000)⟩⟩, ⟨.polynomial 51, [93, 12, 88], ⟨148, true, (79289/200000)⟩⟩, ⟨.polynomial 86, [49, 86], ⟨269, true, (157007/1000000)⟩⟩, ⟨.polynomial 87, [27, 36], ⟨149, true, (16171/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [88, 103, 109, 41, 27, 84], ⟨78, false, (567943/1000000)⟩⟩]
def state73 : List Endpoint := [⟨78, false, (567943/1000000)⟩, ⟨149, true, (16171/125000)⟩, ⟨269, true, (157007/1000000)⟩, ⟨148, true, (79289/200000)⟩, ⟨146, true, (345793/1000000)⟩, ⟨347, true, (379767/1000000)⟩, ⟨347, false, (322957/500000)⟩, ⟨289, true, (50767/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨78, false, (567943/1000000)⟩, ⟨149, true, (16171/125000)⟩, ⟨269, true, (157007/1000000)⟩, ⟨148, true, (79289/200000)⟩, ⟨146, true, (345793/1000000)⟩, ⟨347, true, (379767/1000000)⟩, ⟨347, false, (322957/500000)⟩, ⟨289, true, (50767/125000)⟩, ⟨258, true, (81333/250000)⟩, ⟨245, true, (331207/1000000)⟩, ⟨78, true, (81027/250000)⟩, ⟨479, true, (29787/200000)⟩, ⟨38, true, (1467/10000)⟩, ⟨67, true, (34527/250000)⟩, ⟨379, true, (104781/1000000)⟩, ⟨36, true, (141343/1000000)⟩, ⟨467, true, (159793/1000000)⟩, ⟨268, true, (106101/1000000)⟩, ⟨568, true, (126231/1000000)⟩, ⟨136, true, (149203/1000000)⟩, ⟨137, true, (137581/1000000)⟩, ⟨127, true, (74043/500000)⟩, ⟨589, true, (153487/1000000)⟩, ⟨489, true, (79879/500000)⟩, ⟨239, true, (140009/1000000)⟩, ⟨158, true, (206011/500000)⟩, ⟨156, true, (337861/1000000)⟩, ⟨378, true, (323053/1000000)⟩, ⟨349, true, (80469/200000)⟩, ⟨29, true, (8507/25000)⟩, ⟨24, true, (17099/50000)⟩, ⟨27, true, (3857/25000)⟩, ⟨469, true, (192707/1000000)⟩, ⟨267, true, (64901/500000)⟩, ⟨126, true, (42709/200000)⟩, ⟨247, false, (317183/500000)⟩, ⟨69, true, (177181/500000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨123, true, (57459/500000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 27, 30, 31, 33, 35, 40, 41, 42, 44, 45, 46, 47, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [56, 71, 77, 31, 76, 7], ⟨789, true, (179577/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [54, 64, 80, 81, 31, 10, 75], ⟨247, true, (191923/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [2, 59, 80, 15, 39, 40, 24], ⟨569, true, (158001/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [3, 60, 81, 16, 79, 2], ⟨689, true, (143047/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [56, 0, 40, 82, 89, 79, 28], ⟨236, true, (97987/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [57, 4, 82, 15, 90, 80, 29], ⟨237, true, (55191/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [57, 10, 40, 79, 45, 76], ⟨346, true, (2333/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [58, 11, 41, 80, 57, 49], ⟨156, false, (124067/200000)⟩⟩]
def state74 : List Endpoint := [⟨156, false, (124067/200000)⟩, ⟨346, true, (2333/20000)⟩, ⟨237, true, (55191/500000)⟩, ⟨236, true, (97987/1000000)⟩, ⟨689, true, (143047/1000000)⟩, ⟨569, true, (158001/1000000)⟩, ⟨247, true, (191923/500000)⟩, ⟨789, true, (179577/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [59, 12, 42, 81, 56, 52], ⟨169, false, (470829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [44, 25, 42, 82, 84, 78, 36], ⟨368, true, (63363/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [59, 28, 27, 82, 39, 47, 86], ⟨69, true, (35437/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [60, 29, 28, 83, 82, 49, 10], ⟨679, true, (106121/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [60, 70, 83, 33, 7, 31, 80], ⟨367, true, (51671/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [61, 71, 84, 34, 85, 39, 10], ⟨567, true, (3797/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [62, 72, 85, 35, 22, 39, 36], ⟨578, true, (22623/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [62, 79, 35, 20, 54, 66], ⟨247, false, (126869/200000)⟩⟩]
def state75 : List Endpoint := [⟨247, false, (126869/200000)⟩, ⟨578, true, (22623/100000)⟩, ⟨567, true, (3797/25000)⟩, ⟨367, true, (51671/500000)⟩, ⟨679, true, (106121/1000000)⟩, ⟨69, true, (35437/100000)⟩, ⟨368, true, (63363/500000)⟩, ⟨169, false, (470829/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [22, 32, 3, 9, 56, 90, 37], ⟨126, true, (213557/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [63, 49, 85, 10, 102, 47, 46], ⟨26, true, (155989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [64, 50, 86, 11, 12, 16, 89], ⟨267, true, (64911/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [60, 76, 9, 6, 47, 30, 42], ⟨469, true, (48201/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 81, 6, 83, 103, 63, 35], ⟨37, true, (117109/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [12, 9, 79, 82, 105, 3, 50], ⟨27, true, (30857/200000)⟩⟩, ⟨.polynomial 62, [4, 104, 95], ⟨24, true, (341989/1000000)⟩⟩, ⟨.polynomial 63, [1, 100, 94], ⟨29, true, (68057/200000)⟩⟩]
def state76 : List Endpoint := [⟨29, true, (68057/200000)⟩, ⟨24, true, (341989/1000000)⟩, ⟨27, true, (30857/200000)⟩, ⟨37, true, (117109/500000)⟩, ⟨469, true, (48201/250000)⟩, ⟨267, true, (64911/500000)⟩, ⟨26, true, (155989/1000000)⟩, ⟨126, true, (213557/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨29, true, (68057/200000)⟩, ⟨24, true, (341989/1000000)⟩, ⟨27, true, (30857/200000)⟩, ⟨37, true, (117109/500000)⟩, ⟨469, true, (48201/250000)⟩, ⟨267, true, (64911/500000)⟩, ⟨126, true, (213557/1000000)⟩, ⟨247, false, (126869/200000)⟩, ⟨578, true, (22623/100000)⟩, ⟨567, true, (3797/25000)⟩, ⟨367, true, (51671/500000)⟩, ⟨69, true, (35437/100000)⟩, ⟨368, true, (63363/500000)⟩, ⟨346, true, (2333/20000)⟩, ⟨236, true, (97987/1000000)⟩, ⟨689, true, (143047/1000000)⟩, ⟨149, true, (16171/125000)⟩, ⟨269, true, (157007/1000000)⟩, ⟨148, true, (79289/200000)⟩, ⟨146, true, (345793/1000000)⟩, ⟨245, true, (331207/1000000)⟩, ⟨38, true, (1467/10000)⟩, ⟨379, true, (104781/1000000)⟩, ⟨268, true, (106101/1000000)⟩, ⟨136, true, (149203/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨123, true, (57459/500000)⟩, ⟨378, false, (140677/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨38, false, (132498879/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 17, 19, 20, 25, 26, 27, 28, 33, 36, 38, 41, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 105, 107, 108, 109] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 64, [3, 64, 22], ⟨39, true, (431999/1000000)⟩⟩, ⟨.polynomial 0, [40, 61, 7], ⟨146, false, (284969/500000)⟩⟩, ⟨.polynomial 89, [62, 19, 6], ⟨249, true, (442811/1000000)⟩⟩, ⟨.polynomial 96, [26, 20, 18], ⟨289, true, (81231/200000)⟩⟩, ⟨.polynomial 99, [17, 59, 8], ⟨349, true, (201227/500000)⟩⟩, ⟨.polynomial 69, [29, 17, 52], ⟨138, true, (368929/1000000)⟩⟩, ⟨.polynomial 71, [16, 18, 50], ⟨378, true, (80767/250000)⟩⟩, ⟨.polynomial 72, [19, 62, 22], ⟨389, true, (362773/1000000)⟩⟩]
def state77 : List Endpoint := [⟨389, true, (362773/1000000)⟩, ⟨378, true, (80767/250000)⟩, ⟨138, true, (368929/1000000)⟩, ⟨349, true, (201227/500000)⟩, ⟨289, true, (81231/200000)⟩, ⟨249, true, (442811/1000000)⟩, ⟨146, false, (284969/500000)⟩, ⟨39, true, (431999/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 73, [58, 17, 56], ⟨156, true, (8447/25000)⟩⟩, ⟨.polynomial 74, [59, 17, 55], ⟨158, true, (41223/100000)⟩⟩, ⟨.polynomial 4, [79, 73, 10, 31, 51], ⟨28, true, (8583/62500)⟩⟩, ⟨.polynomial 77, [80, 3, 10, 73, 53], ⟨239, true, (140019/1000000)⟩⟩, ⟨.polynomial 10, [39, 30, 73, 68, 47], ⟨248, true, (2459/20000)⟩⟩, ⟨.polynomial 78, [66, 29, 65, 31, 43], ⟨489, true, (31961/200000)⟩⟩, ⟨.polynomial 79, [67, 63, 66, 4, 44], ⟨589, true, (3071/20000)⟩⟩, ⟨.polynomial 80, [76, 63, 21, 66, 13], ⟨127, true, (148091/1000000)⟩⟩]
def state78 : List Endpoint := [⟨127, true, (148091/1000000)⟩, ⟨589, true, (3071/20000)⟩, ⟨489, true, (31961/200000)⟩, ⟨248, true, (2459/20000)⟩, ⟨239, true, (140019/1000000)⟩, ⟨28, true, (8583/62500)⟩, ⟨158, true, (41223/100000)⟩, ⟨156, true, (8447/25000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 81, [73, 64, 40, 67, 14], ⟨137, true, (13759/100000)⟩⟩, ⟨.polynomial 91, [65, 44, 27, 78, 0, 77, 24], ⟨136, true, (4663/31250)⟩⟩, ⟨.polynomial 22, [9, 5, 65, 38, 8, 78, 57], ⟨568, true, (63139/500000)⟩⟩, ⟨.polynomial 82, [37, 33, 13, 79, 75, 25, 54], ⟨268, true, (26531/250000)⟩⟩, ⟨.polynomial 25, [39, 78, 68, 17, 71, 37, 56], ⟨467, true, (39957/250000)⟩⟩, ⟨.polynomial 26, [72, 17, 67, 18, 39, 79, 57], ⟨478, true, (210501/1000000)⟩⟩, ⟨.polynomial 33, [89, 70, 88, 32, 53, 31, 55], ⟨67, true, (34529/250000)⟩⟩, ⟨.polynomial 36, [43, 68, 77, 81, 84, 49, 61], ⟨479, true, (148951/1000000)⟩⟩]
def state79 : List Endpoint := [⟨479, true, (148951/1000000)⟩, ⟨67, true, (34529/250000)⟩, ⟨478, true, (210501/1000000)⟩, ⟨467, true, (39957/250000)⟩, ⟨268, true, (26531/250000)⟩, ⟨568, true, (63139/500000)⟩, ⟨136, true, (4663/31250)⟩, ⟨137, true, (13759/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨479, true, (148951/1000000)⟩, ⟨67, true, (34529/250000)⟩, ⟨478, true, (210501/1000000)⟩, ⟨467, true, (39957/250000)⟩, ⟨268, true, (26531/250000)⟩, ⟨568, true, (63139/500000)⟩, ⟨136, true, (4663/31250)⟩, ⟨137, true, (13759/100000)⟩, ⟨127, true, (148091/1000000)⟩, ⟨589, true, (3071/20000)⟩, ⟨489, true, (31961/200000)⟩, ⟨239, true, (140019/1000000)⟩, ⟨28, true, (8583/62500)⟩, ⟨156, true, (8447/25000)⟩, ⟨378, true, (80767/250000)⟩, ⟨349, true, (201227/500000)⟩, ⟨29, true, (68057/200000)⟩, ⟨24, true, (341989/1000000)⟩, ⟨27, true, (30857/200000)⟩, ⟨469, true, (48201/250000)⟩, ⟨267, true, (64911/500000)⟩, ⟨126, true, (213557/1000000)⟩, ⟨247, false, (126869/200000)⟩, ⟨69, true, (35437/100000)⟩, ⟨689, true, (143047/1000000)⟩, ⟨269, true, (157007/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨123, true, (57459/500000)⟩, ⟨378, false, (140677/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 19, 24, 25, 26, 28, 29, 30, 31, 35, 39, 41, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 63, 64, 67, 68, 69, 70, 72, 73, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 47, [4, 25, 24], ⟨289, true, (203089/500000)⟩⟩, ⟨.polynomial 48, [36, 8, 47], ⟨347, false, (129181/200000)⟩⟩, ⟨.polynomial 50, [48, 5, 46], ⟨146, true, (86457/250000)⟩⟩, ⟨.polynomial 51, [49, 5, 46], ⟨148, true, (396501/1000000)⟩⟩, ⟨.polynomial 86, [27, 44], ⟨269, true, (15701/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [45, 55, 61, 23, 17, 44], ⟨78, false, (283967/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [46, 56, 62, 24, 61, 5], ⟨789, true, (2806/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [1, 48, 64, 8, 33, 34, 16], ⟨569, true, (79009/500000)⟩⟩]
def state80 : List Endpoint := [⟨569, true, (79009/500000)⟩, ⟨789, true, (2806/15625)⟩, ⟨78, false, (283967/500000)⟩, ⟨269, true, (15701/100000)⟩, ⟨148, true, (396501/1000000)⟩, ⟨146, true, (86457/250000)⟩, ⟨347, false, (129181/200000)⟩, ⟨289, true, (203089/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [2, 49, 65, 9, 63, 1], ⟨689, true, (2861/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [48, 0, 32, 66, 70, 63, 20], ⟨236, true, (24497/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [48, 7, 31, 62, 38, 59], ⟨346, true, (58327/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [49, 8, 32, 63, 47, 43], ⟨169, false, (117707/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [34, 15, 32, 64, 66, 60, 26], ⟨368, true, (126729/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [50, 18, 17, 64, 63, 40, 6], ⟨679, true, (106123/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [50, 56, 64, 22, 4, 20, 61], ⟨367, true, (6459/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [51, 57, 65, 23, 66, 28, 7], ⟨567, true, (151889/1000000)⟩⟩]
def state81 : List Endpoint := [⟨567, true, (151889/1000000)⟩, ⟨367, true, (6459/62500)⟩, ⟨679, true, (106123/1000000)⟩, ⟨368, true, (126729/1000000)⟩, ⟨169, false, (117707/250000)⟩, ⟨346, true, (58327/500000)⟩, ⟨236, true, (24497/250000)⟩, ⟨689, true, (2861/20000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [14, 19, 1, 5, 45, 69, 24], ⟨126, true, (213561/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [51, 36, 64, 6, 78, 34, 33], ⟨26, true, (19499/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [48, 59, 5, 3, 33, 18, 28], ⟨469, true, (192841/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [7, 5, 61, 63, 79, 1, 35], ⟨27, true, (154287/1000000)⟩⟩, ⟨.polynomial 63, [0, 76, 70], ⟨29, true, (340287/1000000)⟩⟩, ⟨.polynomial 0, [59, 73, 4], ⟨146, false, (284967/500000)⟩⟩, ⟨.polynomial 89, [74, 17, 3], ⟨249, true, (442851/1000000)⟩⟩, ⟨.polynomial 96, [27, 18, 14], ⟨289, true, (50773/125000)⟩⟩]
def state82 : List Endpoint := [⟨289, true, (50773/125000)⟩, ⟨249, true, (442851/1000000)⟩, ⟨146, false, (284967/500000)⟩, ⟨29, true, (340287/1000000)⟩, ⟨27, true, (154287/1000000)⟩, ⟨469, true, (192841/1000000)⟩, ⟨26, true, (19499/125000)⟩, ⟨126, true, (213561/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨289, true, (50773/125000)⟩, ⟨249, true, (442851/1000000)⟩, ⟨146, false, (284967/500000)⟩, ⟨29, true, (340287/1000000)⟩, ⟨126, true, (213561/1000000)⟩, ⟨567, true, (151889/1000000)⟩, ⟨367, true, (6459/62500)⟩, ⟨346, true, (58327/500000)⟩, ⟨269, true, (15701/100000)⟩, ⟨148, true, (396501/1000000)⟩, ⟨146, true, (86457/250000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 7, 8, 9, 13, 19, 20, 21, 50, 52, 55, 57, 60, 62, 65, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 80, [27, 20, 4, 22, 2], ⟨127, true, (37023/250000)⟩⟩, ⟨.polynomial 25, [11, 26, 21, 2, 23, 9, 16], ⟨467, true, (159841/1000000)⟩⟩, ⟨.polynomial 26, [24, 2, 21, 3, 11, 27, 17], ⟨478, true, (105261/500000)⟩⟩, ⟨.polynomial 33, [36, 23, 35, 9, 16, 8, 17], ⟨67, true, (138119/1000000)⟩⟩, ⟨.polynomial 84, [0, 35, 21], ⟨78, true, (324119/1000000)⟩⟩, ⟨.polynomial 46, [4, 30, 23], ⟨129, true, (83523/250000)⟩⟩, ⟨.polynomial 94, [13, 12, 4], ⟨347, true, (379839/1000000)⟩⟩, ⟨.polynomial 50, [29, 5, 27], ⟨146, true, (345841/1000000)⟩⟩]
def state83 : List Endpoint := [⟨146, true, (345841/1000000)⟩, ⟨347, true, (379839/1000000)⟩, ⟨129, true, (83523/250000)⟩, ⟨78, true, (324119/1000000)⟩, ⟨67, true, (138119/1000000)⟩, ⟨478, true, (105261/500000)⟩, ⟨467, true, (159841/1000000)⟩, ⟨127, true, (37023/250000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 51, [30, 5, 27], ⟨148, true, (198261/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [25, 1, 13, 35, 21, 33], ⟨346, true, (7291/62500)⟩⟩]
def state84 : List Endpoint := [⟨346, true, (7291/62500)⟩, ⟨148, true, (198261/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-340287/1000000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-83523/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-198261/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-7291/62500),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-379839/1000000),[])]
def factor8 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-345841/1000000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-324119/1000000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor29 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-305209/1000000),[])]
def factor30 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor31 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
namespace CoordinateRelation32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (340287/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((340287/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (83523/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((83523/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (198261/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((198261/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (7291/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((7291/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (379839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((379839/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (345841/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((345841/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (324119/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((324119/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation32.terms (by simpa [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((133701/1000000),(46863/100000)), ((89461/500000),(71827/125000)), ((536899/1000000),(437251/500000)), ((536899/1000000),(437251/500000)), ((536899/1000000),(437251/500000)), ((536899/1000000),(875719/1000000)), ((224551/500000),(817123/1000000)), ((226163/1000000),(529441/1000000)), ((247/1600),(228997/500000)), ((91403/200000),(12228/15625)), ((800237/1000000),1), ((133701/1000000),(59801/125000)), ((126199/1000000),(261387/500000)), ((826757/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((43339/250000),(31657/55000)), ((107207/200000),(875039/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(175247/200000)), ((429631/1000000),(822033/1000000)), ((43301/200000),(561747/1000000)), ((70447/500000),(27669/50000)), ((435551/1000000),(156699/200000)), ((79179/100000),1), ((16533/125000),(479973/1000000)), ((12507/100000),(528279/1000000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(43339/250000)⟩, ⟨1,11,true,(16533/125000)⟩, ⟨2,12,true,(12507/100000)⟩, ⟨3,2,false,(875039/1000000)⟩, ⟨4,11,false,(479973/1000000)⟩, ⟨5,5,false,(175247/200000)⟩, ⟨6,6,false,(822033/1000000)⟩, ⟨7,8,false,(27669/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmmppm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((66269/500000),(470329/1000000)), ((43339/250000),(31657/55000)), ((107207/200000),(875039/1000000)), ((107207/200000),(175247/200000)), ((107207/200000),(875039/1000000)), ((107207/200000),(175247/200000)), ((429631/1000000),(822033/1000000)), ((55067/250000),(530607/1000000)), ((70447/500000),(23099/50000)), ((224429/500000),(783379/1000000)), ((79179/100000),1), ((16533/125000),(479973/1000000)), ((12507/100000),(528279/1000000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,7,false,(530607/1000000)⟩, ⟨9,9,false,(783379/1000000)⟩, ⟨10,7,true,(55067/250000)⟩, ⟨11,8,false,(23099/50000)⟩, ⟨12,9,true,(224429/500000)⟩, ⟨13,3,false,(175247/200000)⟩, ⟨14,4,false,(875039/1000000)⟩, ⟨15,0,true,(66269/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((66269/500000),(470329/1000000)), ((43339/250000),(574833/1000000)), ((107207/200000),(17499/20000)), ((107207/200000),(17499/20000)), ((107207/200000),(17499/20000)), ((107207/200000),(875981/1000000)), ((429631/1000000),(822033/1000000)), ((55067/250000),(530607/1000000)), ((70447/500000),(23099/50000)), ((224429/500000),(783379/1000000)), ((79179/100000),1), ((66269/500000),(479973/1000000)), ((125093/1000000),(528279/1000000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨16,11,true,(66269/500000)⟩, ⟨17,2,false,(17499/20000)⟩, ⟨18,4,false,(17499/20000)⟩, ⟨19,3,false,(875981/1000000)⟩, ⟨20,5,false,(875981/1000000)⟩, ⟨21,12,true,(125093/1000000)⟩, ⟨22,3,false,(17499/20000)⟩, ⟨23,1,false,(574833/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((26511/200000),(469097/1000000)), ((8709/50000),(574833/1000000)), ((107207/200000),(17499/20000)), ((107207/200000),(17499/20000)), ((107207/200000),(17499/20000)), ((107207/200000),(875981/1000000)), ((224521/500000),(822033/1000000)), ((55067/250000),(530607/1000000)), ((70447/500000),(23099/50000)), ((453151/1000000),(783379/1000000)), ((20001/25000),1), ((66269/500000),(479973/1000000)), ((125093/1000000),(261551/500000)), ((413273/500000),1)]
def cutGroup3 : List Cut := [⟨24,0,false,(469097/1000000)⟩, ⟨25,6,true,(224521/500000)⟩, ⟨26,9,true,(453151/1000000)⟩, ⟨27,0,true,(26511/200000)⟩, ⟨0,1,true,(8709/50000)⟩, ⟨28,10,true,(20001/25000)⟩, ⟨28,13,true,(413273/500000)⟩, ⟨29,12,false,(261551/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((26511/200000),(469097/1000000)), ((8709/50000),(574833/1000000)), ((107207/200000),(54669/62500)), ((268243/500000),(17499/20000)), ((107207/200000),(17499/20000)), ((107207/200000),(875873/1000000)), ((224521/500000),(817361/1000000)), ((55067/250000),(264809/500000)), ((70447/500000),(23099/50000)), ((453151/1000000),(783379/1000000)), ((20001/25000),1), ((132711/1000000),(95727/200000)), ((62859/500000),(261551/500000)), ((413273/500000),1)]
def cutGroup4 : List Cut := [⟨1,11,true,(132711/1000000)⟩, ⟨2,12,true,(62859/500000)⟩, ⟨3,2,false,(54669/62500)⟩, ⟨30,3,true,(268243/500000)⟩, ⟨4,11,false,(95727/200000)⟩, ⟨5,5,false,(875873/1000000)⟩, ⟨6,6,false,(817361/1000000)⟩, ⟨8,7,false,(264809/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((132757/1000000),(469097/1000000)), ((8709/50000),(574833/1000000)), ((107207/200000),(54669/62500)), ((268243/500000),(17499/20000)), ((107207/200000),(54669/62500)), ((268243/500000),(875873/1000000)), ((224521/500000),(817361/1000000)), ((361/1600),(264809/500000)), ((6147/40000),(57299/125000)), ((456697/1000000),(782743/1000000)), ((20001/25000),1), ((132711/1000000),(95727/200000)), ((62859/500000),(261551/500000)), ((413273/500000),1)]
def cutGroup5 : List Cut := [⟨9,9,false,(782743/1000000)⟩, ⟨10,7,true,(361/1600)⟩, ⟨31,8,true,(6147/40000)⟩, ⟨11,8,false,(57299/125000)⟩, ⟨12,9,true,(456697/1000000)⟩, ⟨13,5,true,(268243/500000)⟩, ⟨14,4,false,(54669/62500)⟩, ⟨15,0,true,(132757/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((132757/1000000),(234419/500000)), ((8709/50000),(287357/500000)), ((268243/500000),(54669/62500)), ((268243/500000),(54669/62500)), ((268243/500000),(54669/62500)), ((268243/500000),(875833/1000000)), ((7017/15625),(817361/1000000)), ((361/1600),(264809/500000)), ((6147/40000),(57299/125000)), ((456697/1000000),(782743/1000000)), ((20001/25000),1), ((132757/1000000),(95727/200000)), ((62859/500000),(261551/500000)), ((413273/500000),1)]
def cutGroup6 : List Cut := [⟨16,11,true,(132757/1000000)⟩, ⟨20,5,false,(875833/1000000)⟩, ⟨22,3,false,(54669/62500)⟩, ⟨22,4,true,(268243/500000)⟩, ⟨23,1,false,(287357/500000)⟩, ⟨24,0,false,(234419/500000)⟩, ⟨25,6,true,(7017/15625)⟩, ⟨32,2,true,(268243/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((132757/1000000),(234419/500000)), ((89461/500000),(287357/500000)), ((268243/500000),(437251/500000)), ((536899/1000000),(54669/62500)), ((268243/500000),(54669/62500)), ((268243/500000),(875833/1000000)), ((7017/15625),(817361/1000000)), ((361/1600),(264809/500000)), ((6147/40000),(57299/125000)), ((456697/1000000),(782743/1000000)), ((800237/1000000),1), ((66831/500000),(95727/200000)), ((126199/1000000),(261387/500000)), ((826757/1000000),1)]
def cutGroup7 : List Cut := [⟨0,1,true,(89461/500000)⟩, ⟨28,10,true,(800237/1000000)⟩, ⟨28,13,true,(826757/1000000)⟩, ⟨29,12,false,(261387/500000)⟩, ⟨1,11,true,(66831/500000)⟩, ⟨2,12,true,(126199/1000000)⟩, ⟨3,2,false,(437251/500000)⟩, ⟨30,3,true,(536899/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((132757/1000000),(234419/500000)), ((89461/500000),(287357/500000)), ((268243/500000),(437251/500000)), ((536899/1000000),(54669/62500)), ((268243/500000),(54669/62500)), ((268243/500000),(875753/1000000)), ((7017/15625),(817123/1000000)), ((226163/1000000),(529441/1000000)), ((247/1600),(228997/500000)), ((456697/1000000),(12228/15625)), ((800237/1000000),1), ((66831/500000),(59801/125000)), ((126199/1000000),(261387/500000)), ((826757/1000000),1)]
def cutGroup8 : List Cut := [⟨4,11,false,(59801/125000)⟩, ⟨5,5,false,(875753/1000000)⟩, ⟨6,6,false,(817123/1000000)⟩, ⟨8,7,false,(529441/1000000)⟩, ⟨9,9,false,(12228/15625)⟩, ⟨10,7,true,(226163/1000000)⟩, ⟨31,8,true,(247/1600)⟩, ⟨11,8,false,(228997/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((133701/1000000),(234419/500000)), ((89461/500000),(287357/500000)), ((268243/500000),(437251/500000)), ((536899/1000000),(437251/500000)), ((536899/1000000),(437251/500000)), ((536899/1000000),(875719/1000000)), ((7017/15625),(817123/1000000)), ((226163/1000000),(529441/1000000)), ((247/1600),(228997/500000)), ((91403/200000),(12228/15625)), ((800237/1000000),1), ((133701/1000000),(59801/125000)), ((126199/1000000),(261387/500000)), ((826757/1000000),1)]
def cutGroup9 : List Cut := [⟨12,9,true,(91403/200000)⟩, ⟨13,5,true,(536899/1000000)⟩, ⟨14,4,false,(437251/500000)⟩, ⟨15,0,true,(133701/1000000)⟩, ⟨16,11,true,(133701/1000000)⟩, ⟨20,5,false,(875719/1000000)⟩, ⟨22,3,false,(437251/500000)⟩, ⟨22,4,true,(536899/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨23,1,false,(71827/125000)⟩, ⟨24,0,false,(46863/100000)⟩, ⟨25,6,true,(224551/500000)⟩, ⟨32,2,true,(536899/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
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
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  exact coordinate_bounds p hbox hs hstate84


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((787603087/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-388671347/6250000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-13046281619/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4023316333/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-65597970013/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-10020941921/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-118704659337/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-15781/200000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-28283756487/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((11516402789/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-12301000583/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨148, false, (741044111571/1000000000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨378, false, (17044427487/31250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨348, false, (343065683901/1000000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨245, false, (628880506677/1000000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨18, false, (371009/500000)⟩, ⟨58, false, (866299/1000000)⟩, ⟨15, false, (162224056259/250000000000)⟩, ⟨49, false, (407707907799/500000000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨45, false, (324911198499/500000000000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨28, false, (29640537203/62500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (156385066593/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (371119493323/1000000000000)⟩, ⟨249, true, (189066361171/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (391797551949/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5513566383/31250000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (168470607813/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((168470607813/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (463101/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((463101/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (741044111571/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((741044111571/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (824478957/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((824478957/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (17044427487/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((17044427487/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (662403121411/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((662403121411/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (437251/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((437251/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (4111294857/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((4111294857/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (343065683901/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((343065683901/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (875065593917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((875065593917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (105787638123/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((105787638123/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (273391041021/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((273391041021/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (773216117123/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((773216117123/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (418615934017/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((418615934017/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (433592184473/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((433592184473/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (437750625963/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((437750625963/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (628880506677/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((628880506677/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (866299/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((866299/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (371009/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((371009/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (866299/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((866299/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (162224056259/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((162224056259/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (407707907799/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((407707907799/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (371009/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((371009/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (324911198499/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((324911198499/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51717225917/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51717225917/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (119295220139/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((119295220139/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (283842336379/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((283842336379/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (29640537203/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((29640537203/62500000000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (156385066593/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-156385066593/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (124934406083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-124934406083/1000000000000))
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (371119493323/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-371119493323/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (189066361171/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-189066361171/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (391797551949/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-391797551949/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5513566383/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5513566383/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (536899/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-536899/1000000))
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
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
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
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(1,[58, 269]), (-1,[589, 26]), (-1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 9 5 1 6 7
def clause : Clause := [[(-1,[156, 279]), (-1,[167, 259]), (1,[567, 129]), (-1,[157, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 7 2 4 5 6
def clause : Clause := [[(-1,[245, 167]), (1,[456, 127]), (-1,[256, 147]), (-1,[246, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (1,[38, 269]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by simpa [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C56.terms (by simpa [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.1
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 67, 44], ⟨126, false, (251751/500000)⟩⟩, ⟨.polynomial 1, [12, 60, 33], ⟨127, false, (360783/1000000)⟩⟩, ⟨.polynomial 2, [2, 35, 34], ⟨789, false, (487883/1000000)⟩⟩, ⟨.polynomial 3, [97, 85, 95, 92, 31], ⟨13, true, (6873/62500)⟩⟩, ⟨.polynomial 4, [98, 77, 94, 92, 28], ⟨28, true, (21871/200000)⟩⟩, ⟨.polynomial 5, [99, 73, 97, 77, 34], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [100, 64, 96, 76, 33], ⟨239, true, (109423/1000000)⟩⟩, ⟨.polynomial 7, [75, 71, 74, 72, 23], ⟨126, true, (157511/1000000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (157511/1000000)⟩, ⟨239, true, (109423/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨28, true, (21871/200000)⟩, ⟨13, true, (6873/62500)⟩, ⟨789, false, (487883/1000000)⟩, ⟨127, false, (360783/1000000)⟩, ⟨126, false, (251751/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [102, 63, 97, 78, 33], ⟨235, true, (122763/1000000)⟩⟩, ⟨.polynomial 9, [3, 65, 79, 66, 14], ⟨234, true, (14041/125000)⟩⟩, ⟨.polynomial 10, [0, 52, 78, 66, 19], ⟨248, true, (10957/100000)⟩⟩, ⟨.polynomial 11, [91, 56, 90, 57, 34], ⟨589, true, (96001/1000000)⟩⟩, ⟨.polynomial 12, [80, 50, 74, 59, 25], ⟨149, true, (118723/1000000)⟩⟩, ⟨.polynomial 13, [81, 46, 76, 56, 15], ⟨127, true, (12211/100000)⟩⟩, ⟨.polynomial 14, [71, 47, 68, 57, 16], ⟨137, true, (12211/100000)⟩⟩, ⟨.polynomial 15, [82, 56, 79, 59, 14], ⟨456, true, (51533/500000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (51533/500000)⟩, ⟨137, true, (12211/100000)⟩, ⟨127, true, (12211/100000)⟩, ⟨149, true, (118723/1000000)⟩, ⟨589, true, (96001/1000000)⟩, ⟨248, true, (10957/100000)⟩, ⟨234, true, (14041/125000)⟩, ⟨235, true, (122763/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [91, 75, 90, 76, 13], ⟨27, true, (21273/200000)⟩⟩, ⟨.polynomial 17, [12, 65, 90, 87, 27], ⟨38, true, (56157/500000)⟩⟩, ⟨.polynomial 18, [101, 6, 91, 64, 37], ⟨489, true, (105421/1000000)⟩⟩, ⟨.polynomial 19, [95, 50, 92, 54, 37], ⟨689, true, (121949/1000000)⟩⟩, ⟨.polynomial 20, [110, 65, 99, 86, 41], ⟨259, true, (161201/1000000)⟩⟩, ⟨.polynomial 21, [100, 2, 94, 66, 42], ⟨589, true, (57611/500000)⟩⟩, ⟨.polynomial 22, [91, 100, 69, 5, 90, 103, 35], ⟨47, true, (123953/1000000)⟩⟩, ⟨.polynomial 23, [57, 13, 73, 91, 76, 90, 37], ⟨136, true, (140487/1000000)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (140487/1000000)⟩, ⟨47, true, (123953/1000000)⟩, ⟨589, true, (57611/500000)⟩, ⟨259, true, (161201/1000000)⟩, ⟨689, true, (121949/1000000)⟩, ⟨489, true, (105421/1000000)⟩, ⟨38, true, (56157/500000)⟩, ⟨27, true, (21273/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [65, 13, 59, 93, 63, 91, 39], ⟨568, true, (97777/1000000)⟩⟩, ⟨.polynomial 25, [3, 116, 98, 89, 104, 86, 44], ⟨269, true, (14603/125000)⟩⟩, ⟨.polynomial 26, [70, 85, 62, 92, 69, 0, 37], ⟨467, true, (131639/1000000)⟩⟩, ⟨.polynomial 27, [70, 85, 60, 93, 69, 86, 38], ⟨478, true, (159223/1000000)⟩⟩, ⟨.polynomial 28, [69, 87, 64, 7, 68, 2, 39], ⟨567, true, (47371/500000)⟩⟩, ⟨.polynomial 29, [24, 79, 102, 100, 119, 80, 39], ⟨36, true, (118939/1000000)⟩⟩, ⟨.polynomial 30, [65, 117, 106, 83, 107, 80, 33], ⟨16, true, (23603/200000)⟩⟩, ⟨.polynomial 31, [102, 18, 81, 99, 24, 75, 40], ⟨269, true, (60631/500000)⟩⟩]
def state3 : List Endpoint := [⟨269, true, (60631/500000)⟩, ⟨16, true, (23603/200000)⟩, ⟨36, true, (118939/1000000)⟩, ⟨567, true, (47371/500000)⟩, ⟨478, true, (159223/1000000)⟩, ⟨467, true, (131639/1000000)⟩, ⟨269, true, (14603/125000)⟩, ⟨568, true, (97777/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨269, true, (60631/500000)⟩, ⟨16, true, (23603/200000)⟩, ⟨36, true, (118939/1000000)⟩, ⟨567, true, (47371/500000)⟩, ⟨478, true, (159223/1000000)⟩, ⟨467, true, (131639/1000000)⟩, ⟨568, true, (97777/1000000)⟩, ⟨136, true, (140487/1000000)⟩, ⟨47, true, (123953/1000000)⟩, ⟨589, true, (57611/500000)⟩, ⟨689, true, (121949/1000000)⟩, ⟨38, true, (56157/500000)⟩, ⟨456, true, (51533/500000)⟩, ⟨137, true, (12211/100000)⟩, ⟨127, true, (12211/100000)⟩, ⟨149, true, (118723/1000000)⟩, ⟨234, true, (14041/125000)⟩, ⟨235, true, (122763/1000000)⟩, ⟨126, true, (157511/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨28, true, (21871/200000)⟩, ⟨13, true, (6873/62500)⟩, ⟨127, false, (360783/1000000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨148, false, (741044111571/1000000000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨378, false, (17044427487/31250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨348, false, (343065683901/1000000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨245, false, (628880506677/1000000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨58, false, (866299/1000000)⟩, ⟨15, false, (162224056259/250000000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨28, false, (29640537203/62500000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (189066361171/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (391797551949/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5513566383/31250000000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 22, 23, 24, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 77, 78, 79, 81, 82, 84, 88, 89, 91, 93, 95, 96, 98, 99, 100, 101, 102, 105, 106, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 121, 122, 124, 125, 126] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [92, 58, 87, 71, 91, 12, 38], ⟨56, true, (25899/200000)⟩⟩, ⟨.polynomial 33, [76, 55, 72, 60, 74, 58, 23], ⟨456, true, (14983/125000)⟩⟩, ⟨.polynomial 34, [75, 52, 2, 61, 74, 56, 24], ⟨469, true, (152703/1000000)⟩⟩, ⟨.polynomial 35, [71, 83, 81, 73, 93, 54, 26], ⟨27, true, (115511/1000000)⟩⟩, ⟨.polynomial 36, [93, 58, 89, 69, 25, 7, 33], ⟨67, true, (98681/1000000)⟩⟩, ⟨.polynomial 37, [21, 57, 79, 69, 24, 2, 37], ⟨269, true, (1601/12500)⟩⟩, ⟨.polynomial 38, [99, 61, 23, 84, 95, 74, 54], ⟨379, true, (20289/200000)⟩⟩, ⟨.polynomial 39, [82, 57, 69, 75, 81, 62, 43], ⟨479, true, (60979/500000)⟩⟩]
def state4 : List Endpoint := [⟨479, true, (60979/500000)⟩, ⟨379, true, (20289/200000)⟩, ⟨269, true, (1601/12500)⟩, ⟨67, true, (98681/1000000)⟩, ⟨27, true, (115511/1000000)⟩, ⟨469, true, (152703/1000000)⟩, ⟨456, true, (14983/125000)⟩, ⟨56, true, (25899/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [4, 86, 76], ⟨29, true, (301511/1000000)⟩⟩, ⟨.polynomial 41, [10, 88, 62], ⟨18, true, (60803/200000)⟩⟩, ⟨.polynomial 42, [89, 50, 20], ⟨69, false, (13027/20000)⟩⟩, ⟨.polynomial 43, [84, 82, 9], ⟨245, true, (38233/125000)⟩⟩, ⟨.polynomial 44, [50, 26, 71], ⟨247, false, (82549/125000)⟩⟩, ⟨.polynomial 45, [84, 82, 19], ⟨258, true, (283777/1000000)⟩⟩, ⟨.polynomial 46, [28, 82, 64], ⟨129, true, (30811/100000)⟩⟩, ⟨.polynomial 47, [84, 9, 25], ⟨289, true, (343029/1000000)⟩⟩]
def state5 : List Endpoint := [⟨289, true, (343029/1000000)⟩, ⟨129, true, (30811/100000)⟩, ⟨258, true, (283777/1000000)⟩, ⟨247, false, (82549/125000)⟩, ⟨245, true, (38233/125000)⟩, ⟨69, false, (13027/20000)⟩, ⟨18, true, (60803/200000)⟩, ⟨29, true, (301511/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [45, 29, 73], ⟨357, false, (10303/15625)⟩⟩, ⟨.polynomial 49, [76, 22, 71], ⟨146, true, (317639/1000000)⟩⟩, ⟨.polynomial 50, [77, 22, 69], ⟨148, true, (345223/1000000)⟩⟩, ⟨.polynomial 51, [76, 22, 73], ⟨156, true, (140371/500000)⟩⟩, ⟨.polynomial 52, [11, 9], ⟨26, true, (109537/1000000)⟩⟩, ⟨.polynomial 53, [84, 4], ⟨358, true, (19833/200000)⟩⟩, ⟨.polynomial 54, [3, 45], ⟨489, true, (117813/1000000)⟩⟩, ⟨.polynomial 55, [39], ⟨123, true, (14041/125000)⟩⟩]
def state6 : List Endpoint := [⟨123, true, (14041/125000)⟩, ⟨489, true, (117813/1000000)⟩, ⟨358, true, (19833/200000)⟩, ⟨26, true, (109537/1000000)⟩, ⟨156, true, (140371/500000)⟩, ⟨148, true, (345223/1000000)⟩, ⟨146, true, (317639/1000000)⟩, ⟨357, false, (10303/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [109], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 57, [92], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [72, 94, 104, 22, 46, 66], ⟨78, false, (112909/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,1, false⟩, [73, 95, 105, 23, 118, 61], ⟨127, false, (88099/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,8, true⟩, [74, 96, 106, 24, 75, 61], ⟨278, false, (646707/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [75, 97, 107, 25, 117, 17, 89], ⟨457, true, (7077/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [76, 98, 108, 26, 113, 16, 39], ⟨578, true, (11759/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [77, 99, 109, 27, 108, 15], ⟨789, true, (169889/1000000)⟩⟩]
def state7 : List Endpoint := [⟨789, true, (169889/1000000)⟩, ⟨578, true, (11759/62500)⟩, ⟨457, true, (7077/50000)⟩, ⟨278, false, (646707/1000000)⟩, ⟨127, false, (88099/250000)⟩, ⟨78, false, (112909/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [75, 91, 113, 40, 114, 92, 88], ⟨579, true, (14539/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [75, 90, 114, 117, 126, 50, 9], ⟨237, true, (20007/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [76, 91, 115, 118, 126, 22, 108], ⟨247, true, (42791/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [77, 92, 116, 119, 14, 106, 53], ⟨267, true, (20923/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [77, 42, 115, 35, 129, 53, 112], ⟨236, true, (19239/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [10, 86, 116, 32, 119, 4, 46], ⟨569, true, (142381/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [11, 87, 117, 33, 115, 6], ⟨689, true, (17789/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [78, 37, 110, 112, 77, 101], ⟨146, false, (119617/200000)⟩⟩]
def state8 : List Endpoint := [⟨146, false, (119617/200000)⟩, ⟨689, true, (17789/125000)⟩, ⟨569, true, (142381/1000000)⟩, ⟨236, true, (19239/200000)⟩, ⟨267, true, (20923/200000)⟩, ⟨247, true, (42791/125000)⟩, ⟨237, true, (20007/200000)⟩, ⟨579, true, (14539/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨146, false, (119617/200000)⟩, ⟨689, true, (17789/125000)⟩, ⟨569, true, (142381/1000000)⟩, ⟨236, true, (19239/200000)⟩, ⟨267, true, (20923/200000)⟩, ⟨247, true, (42791/125000)⟩, ⟨237, true, (20007/200000)⟩, ⟨579, true, (14539/125000)⟩, ⟨789, true, (169889/1000000)⟩, ⟨578, true, (11759/62500)⟩, ⟨457, true, (7077/50000)⟩, ⟨278, false, (646707/1000000)⟩, ⟨127, false, (88099/250000)⟩, ⟨78, false, (112909/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (14041/125000)⟩, ⟨489, true, (117813/1000000)⟩, ⟨358, true, (19833/200000)⟩, ⟨156, true, (140371/500000)⟩, ⟨148, true, (345223/1000000)⟩, ⟨146, true, (317639/1000000)⟩, ⟨129, true, (30811/100000)⟩, ⟨247, false, (82549/125000)⟩, ⟨245, true, (38233/125000)⟩, ⟨18, true, (60803/200000)⟩, ⟨29, true, (301511/1000000)⟩, ⟨479, true, (60979/500000)⟩, ⟨379, true, (20289/200000)⟩, ⟨456, true, (14983/125000)⟩, ⟨36, true, (118939/1000000)⟩, ⟨478, true, (159223/1000000)⟩, ⟨467, true, (131639/1000000)⟩, ⟨568, true, (97777/1000000)⟩, ⟨136, true, (140487/1000000)⟩, ⟨38, true, (56157/500000)⟩, ⟨127, true, (12211/100000)⟩, ⟨149, true, (118723/1000000)⟩, ⟨234, true, (14041/125000)⟩, ⟨126, true, (157511/1000000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨148, false, (741044111571/1000000000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨378, false, (17044427487/31250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨348, false, (343065683901/1000000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨245, false, (628880506677/1000000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨58, false, (866299/1000000)⟩, ⟨15, false, (162224056259/250000000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (189066361171/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (391797551949/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5513566383/31250000000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 27, 28, 30, 31, 32, 33, 38, 42, 44, 45, 46, 47, 51, 54, 55, 56, 58, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 128, 129, 131, 132, 133] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [56, 29, 82, 84, 53, 14], ⟨156, false, (634861/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [56, 22, 40, 85, 39, 80], ⟨346, true, (114473/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [57, 23, 41, 86, 53, 43], ⟨169, false, (236823/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [26, 35, 7, 87, 89, 81, 79], ⟨368, true, (119193/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [56, 37, 85, 86, 30, 95, 91], ⟨69, true, (331761/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [57, 38, 86, 87, 85, 12, 13], ⟨679, true, (105051/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [57, 72, 86, 42, 9, 40, 83], ⟨367, true, (5081/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [58, 73, 87, 43, 89, 26, 9], ⟨567, true, (3399/25000)⟩⟩]
def state9 : List Endpoint := [⟨567, true, (3399/25000)⟩, ⟨367, true, (5081/50000)⟩, ⟨679, true, (105051/1000000)⟩, ⟨69, true, (331761/1000000)⟩, ⟨368, true, (119193/1000000)⟩, ⟨169, false, (236823/500000)⟩, ⟨346, true, (114473/1000000)⟩, ⟨156, false, (634861/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [19, 73, 89, 12, 32, 18, 82], ⟨456, true, (130591/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [20, 74, 90, 13, 92, 36, 26], ⟨469, true, (38961/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [57, 0, 87, 8, 110, 109, 36], ⟨26, true, (28613/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [58, 1, 88, 9, 27, 96, 33], ⟨126, true, (205373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [59, 2, 89, 10, 18, 17, 92], ⟨267, true, (122533/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [57, 78, 9, 6, 28, 103, 38], ⟨16, true, (16403/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [14, 83, 46, 86, 99, 2], ⟨127, true, (139849/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [15, 84, 47, 87, 94, 49], ⟨137, true, (129759/1000000)⟩⟩]
def state10 : List Endpoint := [⟨137, true, (129759/1000000)⟩, ⟨127, true, (139849/1000000)⟩, ⟨16, true, (16403/100000)⟩, ⟨267, true, (122533/1000000)⟩, ⟨126, true, (205373/1000000)⟩, ⟨26, true, (28613/200000)⟩, ⟨469, true, (38961/250000)⟩, ⟨456, true, (130591/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [58, 83, 47, 88, 65, 94], ⟨347, false, (160939/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [59, 84, 48, 89, 65, 62], ⟨378, false, (539197/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [17, 87, 10, 89, 115, 33, 48], ⟨37, true, (214443/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [16, 13, 85, 88, 117, 8, 45], ⟨27, true, (143771/1000000)⟩⟩, ⟨.polynomial 58, [107, 83], ⟨289, true, (388711/1000000)⟩⟩, ⟨.polynomial 59, [106, 72], ⟨249, true, (24997/62500)⟩⟩, ⟨.polynomial 60, [11, 117, 106], ⟨24, true, (65813/200000)⟩⟩, ⟨.polynomial 61, [3, 111, 103], ⟨29, true, (329771/1000000)⟩⟩]
def state11 : List Endpoint := [⟨29, true, (329771/1000000)⟩, ⟨24, true, (65813/200000)⟩, ⟨249, true, (24997/62500)⟩, ⟨289, true, (388711/1000000)⟩, ⟨27, true, (143771/1000000)⟩, ⟨37, true, (214443/1000000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨347, false, (160939/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨29, true, (329771/1000000)⟩, ⟨24, true, (65813/200000)⟩, ⟨249, true, (24997/62500)⟩, ⟨289, true, (388711/1000000)⟩, ⟨37, true, (214443/1000000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨347, false, (160939/250000)⟩, ⟨137, true, (129759/1000000)⟩, ⟨127, true, (139849/1000000)⟩, ⟨16, true, (16403/100000)⟩, ⟨267, true, (122533/1000000)⟩, ⟨126, true, (205373/1000000)⟩, ⟨26, true, (28613/200000)⟩, ⟨456, true, (130591/1000000)⟩, ⟨567, true, (3399/25000)⟩, ⟨367, true, (5081/50000)⟩, ⟨679, true, (105051/1000000)⟩, ⟨69, true, (331761/1000000)⟩, ⟨368, true, (119193/1000000)⟩, ⟨689, true, (17789/125000)⟩, ⟨236, true, (19239/200000)⟩, ⟨579, true, (14539/125000)⟩, ⟨578, true, (11759/62500)⟩, ⟨457, true, (7077/50000)⟩, ⟨278, false, (646707/1000000)⟩, ⟨127, false, (88099/250000)⟩, ⟨78, false, (112909/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨358, true, (19833/200000)⟩, ⟨148, true, (345223/1000000)⟩, ⟨146, true, (317639/1000000)⟩, ⟨379, true, (20289/200000)⟩, ⟨136, true, (140487/1000000)⟩, ⟨38, true, (56157/500000)⟩, ⟨149, true, (118723/1000000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨58, false, (866299/1000000)⟩, ⟨15, false, (162224056259/250000000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (391797551949/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5513566383/31250000000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 25, 27, 31, 33, 34, 35, 36, 37, 38, 39, 42, 44, 45, 52, 58, 59, 61, 64, 65, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 124] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [4, 78, 32], ⟨39, true, (51111/125000)⟩⟩, ⟨.polynomial 63, [83, 79, 22], ⟨59, true, (37789/125000)⟩⟩, ⟨.polynomial 64, [11, 81, 62], ⟨18, true, (35003/100000)⟩⟩, ⟨.polynomial 65, [77, 76, 16], ⟨245, true, (316591/1000000)⟩⟩, ⟨.polynomial 0, [52, 78, 15], ⟨146, false, (577129/1000000)⟩⟩, ⟨.polynomial 66, [16, 77, 65], ⟨128, true, (391373/1000000)⟩⟩, ⟨.polynomial 1, [14, 77, 64], ⟨129, true, (325849/1000000)⟩⟩, ⟨.polynomial 67, [40, 25, 67], ⟨138, true, (8817/25000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (8817/25000)⟩, ⟨129, true, (325849/1000000)⟩, ⟨128, true, (391373/1000000)⟩, ⟨146, false, (577129/1000000)⟩, ⟨245, true, (316591/1000000)⟩, ⟨18, true, (35003/100000)⟩, ⟨59, true, (37789/125000)⟩, ⟨39, true, (51111/125000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [15, 40, 66], ⟨139, true, (81051/250000)⟩⟩, ⟨.polynomial 69, [24, 27, 66], ⟨378, true, (313813/1000000)⟩⟩, ⟨.polynomial 70, [28, 78, 29], ⟨389, true, (70901/200000)⟩⟩, ⟨.polynomial 71, [74, 25, 72], ⟨156, true, (8049/25000)⟩⟩, ⟨.polynomial 72, [75, 34, 71], ⟨158, true, (5846/15625)⟩⟩, ⟨.polynomial 73, [74, 71, 29], ⟨169, true, (291051/1000000)⟩⟩, ⟨.polynomial 4, [102, 91, 14, 48, 67], ⟨28, true, (61379/500000)⟩⟩, ⟨.polynomial 8, [103, 44, 101, 91, 69], ⟨235, true, (24793/200000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (24793/200000)⟩, ⟨28, true, (61379/500000)⟩, ⟨169, true, (291051/1000000)⟩, ⟨158, true, (5846/15625)⟩, ⟨156, true, (8049/25000)⟩, ⟨389, true, (70901/200000)⟩, ⟨378, true, (313813/1000000)⟩, ⟨139, true, (81051/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [104, 8, 44, 92, 70], ⟨123, true, (123111/1000000)⟩⟩, ⟨.polynomial 75, [105, 6, 16, 93, 71], ⟨239, true, (148781/1000000)⟩⟩, ⟨.polynomial 9, [1, 87, 94, 88, 57], ⟨234, true, (717/6250)⟩⟩, ⟨.polynomial 76, [0, 50, 93, 89, 67], ⟨346, true, (115341/1000000)⟩⟩, ⟨.polynomial 10, [1, 50, 95, 89, 62], ⟨248, true, (23803/200000)⟩⟩, ⟨.polynomial 77, [87, 56, 86, 51, 48], ⟨489, true, (141003/1000000)⟩⟩, ⟨.polynomial 78, [88, 84, 87, 9, 49], ⟨589, true, (5679/40000)⟩⟩, ⟨.polynomial 12, [98, 85, 16, 90, 69], ⟨149, true, (125713/1000000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (125713/1000000)⟩, ⟨589, true, (5679/40000)⟩, ⟨489, true, (141003/1000000)⟩, ⟨248, true, (23803/200000)⟩, ⟨346, true, (115341/1000000)⟩, ⟨234, true, (717/6250)⟩, ⟨239, true, (148781/1000000)⟩, ⟨123, true, (123111/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [99, 85, 35, 88, 19], ⟨127, true, (144927/1000000)⟩⟩, ⟨.polynomial 80, [95, 86, 58, 89, 20], ⟨137, true, (134471/1000000)⟩⟩, ⟨.polynomial 81, [104, 29, 103, 97, 81], ⟨789, true, (177373/1000000)⟩⟩, ⟨.polynomial 23, [13, 8, 95, 102, 18, 101, 74], ⟨136, true, (147699/1000000)⟩⟩, ⟨.polynomial 24, [16, 7, 88, 24, 15, 102, 76], ⟨568, true, (5857/50000)⟩⟩, ⟨.polynomial 25, [6, 41, 106, 102, 27, 101, 79], ⟨269, true, (130403/1000000)⟩⟩, ⟨.polynomial 82, [60, 50, 22, 104, 99, 41, 72], ⟨268, true, (48629/500000)⟩⟩, ⟨.polynomial 26, [62, 102, 92, 33, 95, 1, 75], ⟨467, true, (144231/1000000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (144231/1000000)⟩, ⟨268, true, (48629/500000)⟩, ⟨269, true, (130403/1000000)⟩, ⟨568, true, (5857/50000)⟩, ⟨136, true, (147699/1000000)⟩, ⟨789, true, (177373/1000000)⟩, ⟨137, true, (134471/1000000)⟩, ⟨127, true, (144927/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [96, 35, 91, 34, 62, 103, 76], ⟨478, true, (96429/500000)⟩⟩, ⟨.polynomial 83, [118, 7, 56, 61, 115, 103, 73], ⟨47, true, (146091/1000000)⟩⟩, ⟨.polynomial 29, [19, 102, 111, 54, 34, 52, 77], ⟨36, true, (69409/500000)⟩⟩, ⟨.polynomial 31, [55, 11, 103, 110, 17, 66, 77], ⟨269, true, (70791/500000)⟩⟩, ⟨.polynomial 33, [32, 97, 109, 100, 110, 99, 61], ⟨456, true, (132637/1000000)⟩⟩, ⟨.polynomial 34, [111, 95, 1, 101, 39, 98, 62], ⟨469, true, (83729/500000)⟩⟩, ⟨.polynomial 35, [109, 35, 116, 32, 38, 97, 74], ⟨27, true, (36957/250000)⟩⟩, ⟨.polynomial 36, [125, 100, 122, 54, 67, 53, 79], ⟨67, true, (66447/500000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (66447/500000)⟩, ⟨27, true, (36957/250000)⟩, ⟨469, true, (83729/500000)⟩, ⟨456, true, (132637/1000000)⟩, ⟨269, true, (70791/500000)⟩, ⟨36, true, (69409/500000)⟩, ⟨47, true, (146091/1000000)⟩, ⟨478, true, (96429/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨67, true, (66447/500000)⟩, ⟨27, true, (36957/250000)⟩, ⟨469, true, (83729/500000)⟩, ⟨456, true, (132637/1000000)⟩, ⟨36, true, (69409/500000)⟩, ⟨47, true, (146091/1000000)⟩, ⟨478, true, (96429/500000)⟩, ⟨467, true, (144231/1000000)⟩, ⟨268, true, (48629/500000)⟩, ⟨568, true, (5857/50000)⟩, ⟨136, true, (147699/1000000)⟩, ⟨789, true, (177373/1000000)⟩, ⟨127, true, (144927/1000000)⟩, ⟨589, true, (5679/40000)⟩, ⟨489, true, (141003/1000000)⟩, ⟨346, true, (115341/1000000)⟩, ⟨234, true, (717/6250)⟩, ⟨239, true, (148781/1000000)⟩, ⟨123, true, (123111/1000000)⟩, ⟨235, true, (24793/200000)⟩, ⟨28, true, (61379/500000)⟩, ⟨169, true, (291051/1000000)⟩, ⟨156, true, (8049/25000)⟩, ⟨378, true, (313813/1000000)⟩, ⟨146, false, (577129/1000000)⟩, ⟨245, true, (316591/1000000)⟩, ⟨18, true, (35003/100000)⟩, ⟨59, true, (37789/125000)⟩, ⟨24, true, (65813/200000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨347, false, (160939/250000)⟩, ⟨267, true, (122533/1000000)⟩, ⟨126, true, (205373/1000000)⟩, ⟨69, true, (331761/1000000)⟩, ⟨579, true, (14539/125000)⟩, ⟨278, false, (646707/1000000)⟩, ⟨78, false, (112909/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨15, false, (162224056259/250000000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (391797551949/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5513566383/31250000000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 30, 35, 36, 37, 38, 41, 45, 46, 50, 51, 57, 61, 64, 66, 67, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [89, 34, 19, 79, 87, 73, 58], ⟨379, true, (104749/1000000)⟩⟩, ⟨.polynomial 39, [26, 61, 70, 74, 77, 35, 50], ⟨479, true, (72729/500000)⟩⟩, ⟨.polynomial 40, [3, 81, 75], ⟨29, true, (83457/250000)⟩⟩, ⟨.polynomial 84, [8, 82, 1], ⟨49, true, (384549/1000000)⟩⟩, ⟨.polynomial 85, [4, 84, 63], ⟨78, true, (159447/500000)⟩⟩, ⟨.polynomial 43, [80, 79, 8], ⟨245, true, (318637/1000000)⟩⟩, ⟨.polynomial 44, [57, 18, 72], ⟨247, false, (25503/40000)⟩⟩, ⟨.polynomial 45, [81, 15, 16], ⟨258, true, (153699/500000)⟩⟩]
def state17 : List Endpoint := [⟨258, true, (153699/500000)⟩, ⟨247, false, (25503/40000)⟩, ⟨245, true, (318637/1000000)⟩, ⟨78, true, (159447/500000)⟩, ⟨49, true, (384549/1000000)⟩, ⟨29, true, (83457/250000)⟩, ⟨479, true, (72729/500000)⟩, ⟨379, true, (104749/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [20, 81, 68], ⟨129, true, (330927/1000000)⟩⟩, ⟨.polynomial 86, [24, 79, 11], ⟨349, true, (375799/1000000)⟩⟩, ⟨.polynomial 49, [76, 17, 73], ⟨146, true, (330231/1000000)⟩⟩, ⟨.polynomial 50, [77, 17, 72], ⟨148, true, (189429/500000)⟩⟩, ⟨.polynomial 87, [45, 69], ⟨269, true, (147659/1000000)⟩⟩, ⟨.polynomial 88, [36, 49], ⟨38, true, (70317/500000)⟩⟩, ⟨.polynomial 89, [35, 38], ⟨149, true, (126853/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [72, 88, 94, 16, 35, 67], ⟨78, false, (562349/1000000)⟩⟩]
def state18 : List Endpoint := [⟨78, false, (562349/1000000)⟩, ⟨149, true, (126853/1000000)⟩, ⟨38, true, (70317/500000)⟩, ⟨269, true, (147659/1000000)⟩, ⟨148, true, (189429/500000)⟩, ⟨146, true, (330231/1000000)⟩, ⟨349, true, (375799/1000000)⟩, ⟨129, true, (330927/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [73, 89, 95, 17, 102, 10, 83], ⟨457, true, (143633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [74, 90, 96, 18, 99, 9, 30], ⟨578, true, (210001/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [72, 84, 99, 23, 45, 85, 82], ⟨579, true, (119233/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 84, 100, 102, 47, 13, 95], ⟨247, true, (46741/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [4, 79, 100, 20, 16, 18, 34], ⟨469, true, (2844/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [5, 80, 101, 21, 48, 2, 34], ⟨569, true, (38721/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 81, 102, 22, 100, 33], ⟨689, true, (28821/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [75, 0, 56, 103, 112, 100, 40], ⟨236, true, (24747/250000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (24747/250000)⟩, ⟨689, true, (28821/200000)⟩, ⟨569, true, (38721/250000)⟩, ⟨469, true, (2844/15625)⟩, ⟨247, true, (46741/125000)⟩, ⟨579, true, (119233/1000000)⟩, ⟨578, true, (210001/1000000)⟩, ⟨457, true, (143633/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [76, 35, 103, 19, 113, 101, 41], ⟨237, true, (113533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [76, 14, 57, 100, 76], ⟨126, false, (452271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [77, 15, 58, 101, 76, 17], ⟨269, false, (206411/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [78, 16, 59, 102, 43, 99], ⟨346, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [79, 17, 60, 103, 22, 97], ⟨456, true, (66729/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [80, 18, 61, 104, 78, 66], ⟨156, false, (311841/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [81, 19, 62, 105, 77, 70], ⟨169, false, (469071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [24, 38, 62, 106, 108, 102, 54], ⟨368, true, (15651/125000)⟩⟩]
def state20 : List Endpoint := [⟨368, true, (15651/125000)⟩, ⟨169, false, (469071/1000000)⟩, ⟨156, false, (311841/500000)⟩, ⟨456, true, (66729/500000)⟩, ⟨346, true, (116991/1000000)⟩, ⟨269, false, (206411/500000)⟩, ⟨126, false, (452271/1000000)⟩, ⟨237, true, (113533/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [80, 41, 40, 106, 29, 59, 110], ⟨69, true, (354197/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [81, 42, 41, 107, 106, 14, 44], ⟨679, true, (106447/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [81, 94, 107, 46, 10, 44, 104], ⟨367, true, (51661/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [82, 95, 108, 47, 109, 57, 13], ⟨567, true, (29669/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [66, 43, 1, 8, 54, 112, 48], ⟨126, true, (109351/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [81, 16, 107, 9, 126, 65, 34], ⟨26, true, (38491/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [82, 17, 108, 10, 13, 18, 111], ⟨267, true, (129319/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [68, 98, 7, 4, 77, 120, 65], ⟨16, true, (174333/1000000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (174333/1000000)⟩, ⟨267, true, (129319/1000000)⟩, ⟨26, true, (38491/250000)⟩, ⟨126, true, (109351/500000)⟩, ⟨567, true, (29669/200000)⟩, ⟨367, true, (51661/500000)⟩, ⟨679, true, (106447/1000000)⟩, ⟨69, true, (354197/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨16, true, (174333/1000000)⟩, ⟨267, true, (129319/1000000)⟩, ⟨26, true, (38491/250000)⟩, ⟨126, true, (109351/500000)⟩, ⟨567, true, (29669/200000)⟩, ⟨367, true, (51661/500000)⟩, ⟨679, true, (106447/1000000)⟩, ⟨69, true, (354197/1000000)⟩, ⟨368, true, (15651/125000)⟩, ⟨169, false, (469071/1000000)⟩, ⟨156, false, (311841/500000)⟩, ⟨456, true, (66729/500000)⟩, ⟨269, false, (206411/500000)⟩, ⟨126, false, (452271/1000000)⟩, ⟨236, true, (24747/250000)⟩, ⟨689, true, (28821/200000)⟩, ⟨579, true, (119233/1000000)⟩, ⟨578, true, (210001/1000000)⟩, ⟨457, true, (143633/1000000)⟩, ⟨78, false, (562349/1000000)⟩, ⟨149, true, (126853/1000000)⟩, ⟨38, true, (70317/500000)⟩, ⟨269, true, (147659/1000000)⟩, ⟨148, true, (189429/500000)⟩, ⟨146, true, (330231/1000000)⟩, ⟨349, true, (375799/1000000)⟩, ⟨49, true, (384549/1000000)⟩, ⟨29, true, (83457/250000)⟩, ⟨479, true, (72729/500000)⟩, ⟨379, true, (104749/1000000)⟩, ⟨36, true, (69409/500000)⟩, ⟨467, true, (144231/1000000)⟩, ⟨268, true, (48629/500000)⟩, ⟨136, true, (147699/1000000)⟩, ⟨489, true, (141003/1000000)⟩, ⟨146, false, (577129/1000000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨278, false, (646707/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 36, 37, 38, 39, 44, 47, 48, 50, 54, 64, 69, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 127, 128, 129] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [36, 58, 8, 5, 25, 28, 34], ⟨469, true, (91267/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [36, 63, 32, 66, 76, 4], ⟨127, true, (5883/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 64, 6, 66, 86, 41, 32], ⟨37, true, (1447/6250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [12, 9, 62, 65, 88, 5, 30], ⟨27, true, (76417/500000)⟩⟩, ⟨.polynomial 60, [6, 87, 78], ⟨24, true, (84991/250000)⟩⟩, ⟨.polynomial 61, [1, 83, 77], ⟨29, true, (169417/500000)⟩⟩, ⟨.polynomial 62, [3, 84, 35], ⟨39, true, (429269/1000000)⟩⟩, ⟨.polynomial 63, [88, 85, 23], ⟨59, true, (305233/1000000)⟩⟩]
def state22 : List Endpoint := [⟨59, true, (305233/1000000)⟩, ⟨39, true, (429269/1000000)⟩, ⟨29, true, (169417/500000)⟩, ⟨24, true, (84991/250000)⟩, ⟨27, true, (76417/500000)⟩, ⟨37, true, (1447/6250)⟩, ⟨127, true, (5883/40000)⟩, ⟨469, true, (91267/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [8, 87, 69], ⟨18, true, (360333/1000000)⟩⟩, ⟨.polynomial 65, [83, 82, 20], ⟨245, true, (159729/500000)⟩⟩, ⟨.polynomial 0, [62, 84, 13], ⟨146, false, (2819/5000)⟩⟩, ⟨.polynomial 90, [63, 9, 76], ⟨247, false, (635427/1000000)⟩⟩, ⟨.polynomial 91, [86, 34, 11], ⟨249, true, (423193/1000000)⟩⟩, ⟨.polynomial 66, [16, 45, 74], ⟨128, true, (1278/3125)⟩⟩, ⟨.polynomial 92, [46, 36, 29], ⟨289, true, (194511/500000)⟩⟩, ⟨.polynomial 67, [48, 23, 76], ⟨138, true, (365907/1000000)⟩⟩]
def state23 : List Endpoint := [⟨138, true, (365907/1000000)⟩, ⟨289, true, (194511/500000)⟩, ⟨128, true, (1278/3125)⟩, ⟨249, true, (423193/1000000)⟩, ⟨247, false, (635427/1000000)⟩, ⟨146, false, (2819/5000)⟩, ⟨245, true, (159729/500000)⟩, ⟨18, true, (360333/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [21, 24, 74], ⟨378, true, (32153/100000)⟩⟩, ⟨.polynomial 70, [25, 86, 32], ⟨389, true, (362313/1000000)⟩⟩, ⟨.polynomial 71, [82, 22, 80], ⟨156, true, (66869/200000)⟩⟩, ⟨.polynomial 72, [83, 36, 79], ⟨158, true, (396001/1000000)⟩⟩, ⟨.polynomial 73, [82, 79, 26], ⟨169, true, (292447/1000000)⟩⟩, ⟨.polynomial 4, [107, 98, 15, 42, 76], ⟨28, true, (27117/200000)⟩⟩, ⟨.polynomial 74, [108, 6, 61, 98, 78], ⟨123, true, (15711/125000)⟩⟩, ⟨.polynomial 75, [109, 5, 16, 99, 79], ⟨239, true, (6171/40000)⟩⟩]
def state24 : List Endpoint := [⟨239, true, (6171/40000)⟩, ⟨123, true, (15711/125000)⟩, ⟨28, true, (27117/200000)⟩, ⟨169, true, (292447/1000000)⟩, ⟨158, true, (396001/1000000)⟩, ⟨156, true, (66869/200000)⟩, ⟨389, true, (362313/1000000)⟩, ⟨378, true, (32153/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 9, [1, 94, 100, 95, 67], ⟨234, true, (57541/500000)⟩⟩, ⟨.polynomial 76, [0, 49, 99, 96, 77], ⟨346, true, (117127/1000000)⟩⟩, ⟨.polynomial 10, [1, 49, 101, 96, 72], ⟨248, true, (123581/1000000)⟩⟩, ⟨.polynomial 77, [94, 47, 93, 50, 65], ⟨489, true, (4803/31250)⟩⟩, ⟨.polynomial 78, [95, 91, 94, 8, 66], ⟨589, true, (148617/1000000)⟩⟩, ⟨.polynomial 79, [104, 91, 32, 94, 18], ⟨127, true, (18819/125000)⟩⟩, ⟨.polynomial 80, [101, 92, 63, 95, 19], ⟨137, true, (3471/25000)⟩⟩, ⟨.polynomial 15, [105, 12, 104, 55, 44], ⟨456, true, (8541/62500)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (8541/62500)⟩, ⟨137, true, (3471/25000)⟩, ⟨127, true, (18819/125000)⟩, ⟨589, true, (148617/1000000)⟩, ⟨489, true, (4803/31250)⟩, ⟨248, true, (123581/1000000)⟩, ⟨346, true, (117127/1000000)⟩, ⟨234, true, (57541/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 93, [94, 7, 37, 107, 1, 106, 20], ⟨136, true, (150009/1000000)⟩⟩, ⟨.polynomial 24, [14, 6, 94, 23, 13, 107, 85], ⟨568, true, (123193/1000000)⟩⟩, ⟨.polynomial 94, [100, 36, 26, 108, 60, 107, 46], ⟨45, true, (190077/1000000)⟩⟩, ⟨.polynomial 82, [58, 49, 19, 109, 105, 38, 81], ⟨268, true, (104987/1000000)⟩⟩, ⟨.polynomial 26, [60, 108, 98, 23, 101, 58, 84], ⟨467, true, (153261/1000000)⟩⟩, ⟨.polynomial 27, [102, 22, 97, 24, 60, 109, 85], ⟨478, true, (25323/125000)⟩⟩, ⟨.polynomial 83, [3, 7, 56, 77, 119, 109, 82], ⟨47, true, (74903/500000)⟩⟩, ⟨.polynomial 29, [17, 108, 116, 53, 33, 47, 86], ⟨36, true, (146203/1000000)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (146203/1000000)⟩, ⟨47, true, (74903/500000)⟩, ⟨478, true, (25323/125000)⟩, ⟨467, true, (153261/1000000)⟩, ⟨268, true, (104987/1000000)⟩, ⟨45, true, (190077/1000000)⟩, ⟨568, true, (123193/1000000)⟩, ⟨136, true, (150009/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨36, true, (146203/1000000)⟩, ⟨47, true, (74903/500000)⟩, ⟨478, true, (25323/125000)⟩, ⟨467, true, (153261/1000000)⟩, ⟨268, true, (104987/1000000)⟩, ⟨45, true, (190077/1000000)⟩, ⟨568, true, (123193/1000000)⟩, ⟨136, true, (150009/1000000)⟩, ⟨456, true, (8541/62500)⟩, ⟨137, true, (3471/25000)⟩, ⟨127, true, (18819/125000)⟩, ⟨589, true, (148617/1000000)⟩, ⟨489, true, (4803/31250)⟩, ⟨346, true, (117127/1000000)⟩, ⟨234, true, (57541/500000)⟩, ⟨239, true, (6171/40000)⟩, ⟨123, true, (15711/125000)⟩, ⟨28, true, (27117/200000)⟩, ⟨169, true, (292447/1000000)⟩, ⟨158, true, (396001/1000000)⟩, ⟨156, true, (66869/200000)⟩, ⟨378, true, (32153/100000)⟩, ⟨128, true, (1278/3125)⟩, ⟨146, false, (2819/5000)⟩, ⟨245, true, (159729/500000)⟩, ⟨18, true, (360333/1000000)⟩, ⟨59, true, (305233/1000000)⟩, ⟨29, true, (169417/500000)⟩, ⟨24, true, (84991/250000)⟩, ⟨469, true, (91267/500000)⟩, ⟨267, true, (129319/1000000)⟩, ⟨126, true, (109351/500000)⟩, ⟨567, true, (29669/200000)⟩, ⟨367, true, (51661/500000)⟩, ⟨69, true, (354197/1000000)⟩, ⟨689, true, (28821/200000)⟩, ⟨579, true, (119233/1000000)⟩, ⟨78, false, (562349/1000000)⟩, ⟨269, true, (147659/1000000)⟩, ⟨479, true, (72729/500000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨278, false, (646707/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 29, 30, 31, 32, 34, 35, 39, 41, 43, 44, 45, 47, 55, 56, 59, 62, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [76, 25, 82, 22, 27, 64, 44], ⟨27, true, (4779/31250)⟩⟩, ⟨.polynomial 36, [89, 67, 87, 34, 44, 33, 49], ⟨67, true, (34347/250000)⟩⟩, ⟨.polynomial 95, [16, 65, 77, 78, 18, 41, 58], ⟨379, true, (53413/500000)⟩⟩, ⟨.polynomial 39, [27, 66, 75, 79, 82, 39, 57], ⟨479, true, (74099/500000)⟩⟩, ⟨.polynomial 40, [3, 86, 80], ⟨29, true, (21183/62500)⟩⟩, ⟨.polynomial 84, [6, 87, 1], ⟨49, true, (97751/250000)⟩⟩, ⟨.polynomial 85, [4, 89, 68], ⟨78, true, (80847/250000)⟩⟩, ⟨.polynomial 43, [85, 84, 15], ⟨245, true, (10083/31250)⟩⟩]
def state27 : List Endpoint := [⟨245, true, (10083/31250)⟩, ⟨78, true, (80847/250000)⟩, ⟨49, true, (97751/250000)⟩, ⟨29, true, (21183/62500)⟩, ⟨479, true, (74099/500000)⟩, ⟨379, true, (53413/500000)⟩, ⟨67, true, (34347/250000)⟩, ⟨27, true, (4779/31250)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [64, 18, 77], ⟨247, false, (12639/20000)⟩⟩, ⟨.polynomial 45, [86, 13, 15], ⟨258, true, (16059/50000)⟩⟩, ⟨.polynomial 46, [20, 86, 73], ⟨129, true, (42069/125000)⟩⟩, ⟨.polynomial 96, [41, 15, 73], ⟨278, true, (163653/500000)⟩⟩, ⟨.polynomial 47, [16, 50, 47], ⟨289, true, (396751/1000000)⟩⟩, ⟨.polynomial 97, [63, 22, 82], ⟨347, false, (321613/500000)⟩⟩, ⟨.polynomial 98, [27, 47, 17], ⟨347, true, (37371/100000)⟩⟩, ⟨.polynomial 86, [28, 88, 44], ⟨349, true, (392661/1000000)⟩⟩]
def state28 : List Endpoint := [⟨349, true, (392661/1000000)⟩, ⟨347, true, (37371/100000)⟩, ⟨347, false, (321613/500000)⟩, ⟨289, true, (396751/1000000)⟩, ⟨278, true, (163653/500000)⟩, ⟨129, true, (42069/125000)⟩, ⟨258, true, (16059/50000)⟩, ⟨247, false, (12639/20000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 49, [85, 19, 82], ⟨146, true, (339261/1000000)⟩⟩, ⟨.polynomial 50, [86, 19, 81], ⟨148, true, (48573/125000)⟩⟩, ⟨.polynomial 87, [52, 79], ⟨269, true, (31529/200000)⟩⟩, ⟨.polynomial 88, [40, 56], ⟨38, true, (144783/1000000)⟩⟩, ⟨.polynomial 89, [38, 43], ⟨149, true, (16409/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [82, 97, 103, 20, 38, 78], ⟨78, false, (70031/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [83, 98, 104, 21, 27, 14, 92], ⟨457, true, (73263/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [84, 99, 105, 22, 104, 10], ⟨789, true, (17869/100000)⟩⟩]
def state29 : List Endpoint := [⟨789, true, (17869/100000)⟩, ⟨457, true, (73263/500000)⟩, ⟨78, false, (70031/125000)⟩, ⟨149, true, (16409/125000)⟩, ⟨38, true, (144783/1000000)⟩, ⟨269, true, (31529/200000)⟩, ⟨148, true, (48573/125000)⟩, ⟨146, true, (339261/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [82, 93, 108, 25, 50, 94, 91], ⟨579, true, (119599/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [3, 87, 108, 23, 19, 21, 37], ⟨469, true, (189851/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [4, 88, 109, 24, 52, 1, 37], ⟨569, true, (157529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [5, 89, 110, 25, 108, 3], ⟨689, true, (4527/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [85, 0, 62, 111, 118, 108, 43], ⟨236, true, (49789/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [86, 5, 111, 22, 119, 109, 44], ⟨237, true, (115873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [86, 13, 61, 108, 86], ⟨126, false, (443241/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [87, 14, 62, 109, 86, 20], ⟨269, false, (5041/12500)⟩⟩]
def state30 : List Endpoint := [⟨269, false, (5041/12500)⟩, ⟨126, false, (443241/1000000)⟩, ⟨237, true, (115873/1000000)⟩, ⟨236, true, (49789/500000)⟩, ⟨689, true, (4527/31250)⟩, ⟨569, true, (157529/1000000)⟩, ⟨469, true, (189851/1000000)⟩, ⟨579, true, (119599/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [88, 15, 63, 110, 46, 107], ⟨346, true, (59157/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [89, 16, 64, 111, 25, 105], ⟨456, true, (138301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [90, 17, 65, 112, 88, 76], ⟨156, false, (123119/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [91, 18, 66, 113, 87, 80], ⟨169, false, (467797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [27, 39, 66, 114, 116, 110, 57], ⟨368, true, (126631/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [90, 43, 41, 114, 32, 63, 118], ⟨69, true, (357361/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [91, 44, 42, 115, 114, 13, 14], ⟨679, true, (53459/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [91, 102, 115, 49, 10, 46, 112], ⟨367, true, (20763/200000)⟩⟩]
def state31 : List Endpoint := [⟨367, true, (20763/200000)⟩, ⟨679, true, (53459/500000)⟩, ⟨69, true, (357361/1000000)⟩, ⟨368, true, (126631/1000000)⟩, ⟨169, false, (467797/1000000)⟩, ⟨156, false, (123119/200000)⟩, ⟨456, true, (138301/1000000)⟩, ⟨346, true, (59157/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨367, true, (20763/200000)⟩, ⟨679, true, (53459/500000)⟩, ⟨69, true, (357361/1000000)⟩, ⟨368, true, (126631/1000000)⟩, ⟨169, false, (467797/1000000)⟩, ⟨156, false, (123119/200000)⟩, ⟨456, true, (138301/1000000)⟩, ⟨346, true, (59157/500000)⟩, ⟨269, false, (5041/12500)⟩, ⟨126, false, (443241/1000000)⟩, ⟨237, true, (115873/1000000)⟩, ⟨236, true, (49789/500000)⟩, ⟨689, true, (4527/31250)⟩, ⟨569, true, (157529/1000000)⟩, ⟨469, true, (189851/1000000)⟩, ⟨579, true, (119599/1000000)⟩, ⟨457, true, (73263/500000)⟩, ⟨149, true, (16409/125000)⟩, ⟨38, true, (144783/1000000)⟩, ⟨269, true, (31529/200000)⟩, ⟨148, true, (48573/125000)⟩, ⟨146, true, (339261/1000000)⟩, ⟨349, true, (392661/1000000)⟩, ⟨347, true, (37371/100000)⟩, ⟨347, false, (321613/500000)⟩, ⟨278, true, (163653/500000)⟩, ⟨258, true, (16059/50000)⟩, ⟨49, true, (97751/250000)⟩, ⟨29, true, (21183/62500)⟩, ⟨479, true, (74099/500000)⟩, ⟨379, true, (53413/500000)⟩, ⟨36, true, (146203/1000000)⟩, ⟨467, true, (153261/1000000)⟩, ⟨268, true, (104987/1000000)⟩, ⟨136, true, (150009/1000000)⟩, ⟨137, true, (3471/25000)⟩, ⟨127, true, (18819/125000)⟩, ⟨589, true, (148617/1000000)⟩, ⟨489, true, (4803/31250)⟩, ⟨234, true, (57541/500000)⟩, ⟨239, true, (6171/40000)⟩, ⟨123, true, (15711/125000)⟩, ⟨158, true, (396001/1000000)⟩, ⟨156, true, (66869/200000)⟩, ⟨18, true, (360333/1000000)⟩, ⟨24, true, (84991/250000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨278, false, (646707/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 34, 35, 36, 37, 40, 43, 44, 47, 49, 50, 51, 52, 54, 55, 56, 59, 60, 65, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [58, 69, 82, 36, 83, 43, 13], ⟨567, true, (18977/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [59, 70, 83, 37, 27, 43, 38], ⟨578, true, (55011/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [58, 77, 37, 25, 41, 64], ⟨247, false, (157829/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [27, 35, 3, 10, 44, 88, 39], ⟨126, true, (44397/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [59, 18, 83, 11, 100, 49, 32], ⟨26, true, (78159/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [51, 73, 8, 5, 54, 95, 49], ⟨16, true, (22069/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [52, 74, 9, 6, 28, 35, 44], ⟨469, true, (191421/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [59, 19, 86, 10, 17, 32, 89], ⟨267, true, (6553/50000)⟩⟩]
def state32 : List Endpoint := [⟨267, true, (6553/50000)⟩, ⟨469, true, (191421/1000000)⟩, ⟨16, true, (22069/125000)⟩, ⟨26, true, (78159/500000)⟩, ⟨126, true, (44397/200000)⟩, ⟨247, false, (157829/250000)⟩, ⟨578, true, (55011/250000)⟩, ⟨567, true, (18977/125000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [13, 80, 7, 82, 102, 57, 39], ⟨37, true, (29747/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [13, 10, 78, 81, 104, 4, 37], ⟨27, true, (154479/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [14, 11, 79, 82, 51, 21, 50], ⟨237, true, (116419/1000000)⟩⟩, ⟨.polynomial 60, [6, 104, 95], ⟨24, true, (171159/500000)⟩⟩, ⟨.polynomial 61, [2, 100, 94], ⟨29, true, (340479/1000000)⟩⟩, ⟨.polynomial 62, [4, 101, 43], ⟨39, true, (218901/500000)⟩⟩, ⟨.polynomial 63, [105, 102, 29], ⟨59, true, (305599/1000000)⟩⟩, ⟨.polynomial 64, [9, 104, 86], ⟨18, true, (45319/125000)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (45319/125000)⟩, ⟨59, true, (305599/1000000)⟩, ⟨39, true, (218901/500000)⟩, ⟨29, true, (340479/1000000)⟩, ⟨24, true, (171159/500000)⟩, ⟨237, true, (116419/1000000)⟩, ⟨27, true, (154479/1000000)⟩, ⟨37, true, (29747/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 65, [100, 99, 22], ⟨245, true, (324301/1000000)⟩⟩, ⟨.polynomial 0, [79, 101, 13], ⟨146, false, (560517/1000000)⟩⟩, ⟨.polynomial 91, [102, 37, 11], ⟨249, true, (221033/500000)⟩⟩, ⟨.polynomial 66, [15, 52, 90], ⟨128, true, (104993/250000)⟩⟩, ⟨.polynomial 92, [53, 39, 32], ⟨289, true, (50937/125000)⟩⟩, ⟨.polynomial 67, [55, 24, 92], ⟨138, true, (9241/25000)⟩⟩, ⟨.polynomial 69, [22, 25, 90], ⟨378, true, (161723/500000)⟩⟩, ⟨.polynomial 70, [26, 102, 35], ⟨389, true, (72899/200000)⟩⟩]
def state34 : List Endpoint := [⟨389, true, (72899/200000)⟩, ⟨378, true, (161723/500000)⟩, ⟨138, true, (9241/25000)⟩, ⟨289, true, (50937/125000)⟩, ⟨128, true, (104993/250000)⟩, ⟨249, true, (221033/500000)⟩, ⟨146, false, (560517/1000000)⟩, ⟨245, true, (324301/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨389, true, (72899/200000)⟩, ⟨378, true, (161723/500000)⟩, ⟨138, true, (9241/25000)⟩, ⟨289, true, (50937/125000)⟩, ⟨128, true, (104993/250000)⟩, ⟨249, true, (221033/500000)⟩, ⟨146, false, (560517/1000000)⟩, ⟨245, true, (324301/1000000)⟩, ⟨18, true, (45319/125000)⟩, ⟨59, true, (305599/1000000)⟩, ⟨39, true, (218901/500000)⟩, ⟨29, true, (340479/1000000)⟩, ⟨24, true, (171159/500000)⟩, ⟨237, true, (116419/1000000)⟩, ⟨267, true, (6553/50000)⟩, ⟨469, true, (191421/1000000)⟩, ⟨26, true, (78159/500000)⟩, ⟨126, true, (44397/200000)⟩, ⟨247, false, (157829/250000)⟩, ⟨578, true, (55011/250000)⟩, ⟨567, true, (18977/125000)⟩, ⟨367, true, (20763/200000)⟩, ⟨679, true, (53459/500000)⟩, ⟨69, true, (357361/1000000)⟩, ⟨368, true, (126631/1000000)⟩, ⟨269, false, (5041/12500)⟩, ⟨126, false, (443241/1000000)⟩, ⟨236, true, (49789/500000)⟩, ⟨689, true, (4527/31250)⟩, ⟨579, true, (119599/1000000)⟩, ⟨457, true, (73263/500000)⟩, ⟨149, true, (16409/125000)⟩, ⟨38, true, (144783/1000000)⟩, ⟨269, true, (31529/200000)⟩, ⟨148, true, (48573/125000)⟩, ⟨146, true, (339261/1000000)⟩, ⟨49, true, (97751/250000)⟩, ⟨136, true, (150009/1000000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨278, false, (646707/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 35, 36, 39, 40, 41, 42, 43, 44, 45, 51, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 71, [66, 20, 64], ⟨156, true, (42227/125000)⟩⟩, ⟨.polynomial 72, [67, 20, 63], ⟨158, true, (101511/250000)⟩⟩, ⟨.polynomial 73, [66, 63, 24], ⟨169, true, (146459/500000)⟩⟩, ⟨.polynomial 4, [91, 82, 14, 35, 60], ⟨28, true, (34393/250000)⟩⟩, ⟨.polynomial 74, [92, 6, 45, 82, 62], ⟨123, true, (7901/62500)⟩⟩, ⟨.polynomial 75, [93, 5, 15, 83, 63], ⟨239, true, (156363/1000000)⟩⟩, ⟨.polynomial 9, [1, 78, 84, 79, 51], ⟨234, true, (7199/62500)⟩⟩, ⟨.polynomial 76, [0, 42, 83, 80, 61], ⟨346, true, (59177/500000)⟩⟩]
def state35 : List Endpoint := [⟨346, true, (59177/500000)⟩, ⟨234, true, (7199/62500)⟩, ⟨239, true, (156363/1000000)⟩, ⟨123, true, (7901/62500)⟩, ⟨28, true, (34393/250000)⟩, ⟨169, true, (146459/500000)⟩, ⟨158, true, (101511/250000)⟩, ⟨156, true, (42227/125000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 10, [1, 42, 85, 80, 56], ⟨248, true, (24981/200000)⟩⟩, ⟨.polynomial 77, [78, 40, 77, 43, 49], ⟨489, true, (31599/200000)⟩⟩, ⟨.polynomial 78, [79, 75, 78, 8, 50], ⟨589, true, (15167/100000)⟩⟩, ⟨.polynomial 79, [88, 75, 28, 78, 17], ⟨127, true, (75989/500000)⟩⟩, ⟨.polynomial 80, [85, 76, 49, 79, 18], ⟨137, true, (35009/250000)⟩⟩, ⟨.polynomial 15, [89, 12, 88, 48, 39], ⟨456, true, (142063/1000000)⟩⟩, ⟨.polynomial 93, [78, 7, 35, 91, 1, 90, 32], ⟨136, true, (151719/1000000)⟩⟩, ⟨.polynomial 24, [14, 6, 78, 22, 13, 91, 69], ⟨568, true, (5031/40000)⟩⟩]
def state36 : List Endpoint := [⟨568, true, (5031/40000)⟩, ⟨136, true, (151719/1000000)⟩, ⟨456, true, (142063/1000000)⟩, ⟨137, true, (35009/250000)⟩, ⟨127, true, (75989/500000)⟩, ⟨589, true, (15167/100000)⟩, ⟨489, true, (31599/200000)⟩, ⟨248, true, (24981/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 94, [84, 32, 25, 92, 52, 91, 41], ⟨45, true, (196691/1000000)⟩⟩, ⟨.polynomial 82, [51, 44, 19, 93, 89, 34, 65], ⟨268, true, (21419/200000)⟩⟩, ⟨.polynomial 26, [53, 92, 82, 23, 85, 51, 68], ⟨467, true, (79853/500000)⟩⟩, ⟨.polynomial 27, [86, 22, 81, 24, 53, 93, 69], ⟨478, true, (210591/1000000)⟩⟩, ⟨.polynomial 83, [3, 7, 50, 61, 103, 93, 66], ⟨47, true, (9503/62500)⟩⟩, ⟨.polynomial 29, [17, 92, 100, 48, 32, 45, 70], ⟨36, true, (147721/1000000)⟩⟩, ⟨.polynomial 99, [35, 53, 96, 95, 16, 89, 76], ⟨379, true, (21557/200000)⟩⟩, ⟨.polynomial 35, [97, 31, 103, 27, 34, 85, 65], ⟨27, true, (154981/1000000)⟩⟩]
def state37 : List Endpoint := [⟨27, true, (154981/1000000)⟩, ⟨379, true, (21557/200000)⟩, ⟨36, true, (147721/1000000)⟩, ⟨47, true, (9503/62500)⟩, ⟨478, true, (210591/1000000)⟩, ⟨467, true, (79853/500000)⟩, ⟨268, true, (21419/200000)⟩, ⟨45, true, (196691/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 36, [110, 88, 108, 45, 65, 44, 70], ⟨67, true, (138653/1000000)⟩⟩, ⟨.polynomial 100, [113, 53, 103, 48, 21, 96, 50], ⟨38, true, (73771/500000)⟩⟩, ⟨.polynomial 39, [33, 87, 96, 100, 103, 55, 78], ⟨479, true, (149039/1000000)⟩⟩, ⟨.polynomial 40, [3, 107, 101], ⟨29, true, (340981/1000000)⟩⟩, ⟨.polynomial 101, [7, 110, 95], ⟨14, true, (5282/15625)⟩⟩, ⟨.polynomial 84, [8, 109, 2], ⟨49, true, (394087/1000000)⟩⟩, ⟨.polynomial 85, [5, 111, 90], ⟨78, true, (324653/1000000)⟩⟩, ⟨.polynomial 43, [107, 106, 17], ⟨245, true, (328063/1000000)⟩⟩]
def state38 : List Endpoint := [⟨245, true, (328063/1000000)⟩, ⟨78, true, (324653/1000000)⟩, ⟨49, true, (394087/1000000)⟩, ⟨14, true, (5282/15625)⟩, ⟨29, true, (340981/1000000)⟩, ⟨479, true, (149039/1000000)⟩, ⟨38, true, (73771/500000)⟩, ⟨67, true, (138653/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 44, [86, 20, 99], ⟨247, false, (157631/250000)⟩⟩, ⟨.polynomial 45, [108, 15, 17], ⟨258, true, (32587/100000)⟩⟩, ⟨.polynomial 46, [22, 108, 95], ⟨129, true, (168989/500000)⟩⟩, ⟨.polynomial 96, [49, 17, 95], ⟨278, true, (66231/200000)⟩⟩, ⟨.polynomial 47, [18, 69, 64], ⟨289, true, (102401/250000)⟩⟩, ⟨.polynomial 97, [85, 24, 104], ⟨347, false, (64203/100000)⟩⟩, ⟨.polynomial 98, [30, 59, 19], ⟨347, true, (611/1600)⟩⟩, ⟨.polynomial 86, [31, 110, 54], ⟨349, true, (16111/40000)⟩⟩]
def state39 : List Endpoint := [⟨349, true, (16111/40000)⟩, ⟨347, true, (611/1600)⟩, ⟨347, false, (64203/100000)⟩, ⟨289, true, (102401/250000)⟩, ⟨278, true, (66231/200000)⟩, ⟨129, true, (168989/500000)⟩, ⟨258, true, (32587/100000)⟩, ⟨247, false, (157631/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨349, true, (16111/40000)⟩, ⟨347, true, (611/1600)⟩, ⟨347, false, (64203/100000)⟩, ⟨289, true, (102401/250000)⟩, ⟨278, true, (66231/200000)⟩, ⟨129, true, (168989/500000)⟩, ⟨258, true, (32587/100000)⟩, ⟨247, false, (157631/250000)⟩, ⟨245, true, (328063/1000000)⟩, ⟨78, true, (324653/1000000)⟩, ⟨49, true, (394087/1000000)⟩, ⟨14, true, (5282/15625)⟩, ⟨29, true, (340981/1000000)⟩, ⟨479, true, (149039/1000000)⟩, ⟨38, true, (73771/500000)⟩, ⟨67, true, (138653/1000000)⟩, ⟨27, true, (154981/1000000)⟩, ⟨379, true, (21557/200000)⟩, ⟨36, true, (147721/1000000)⟩, ⟨47, true, (9503/62500)⟩, ⟨478, true, (210591/1000000)⟩, ⟨467, true, (79853/500000)⟩, ⟨268, true, (21419/200000)⟩, ⟨45, true, (196691/1000000)⟩, ⟨568, true, (5031/40000)⟩, ⟨136, true, (151719/1000000)⟩, ⟨137, true, (35009/250000)⟩, ⟨127, true, (75989/500000)⟩, ⟨589, true, (15167/100000)⟩, ⟨489, true, (31599/200000)⟩, ⟨234, true, (7199/62500)⟩, ⟨239, true, (156363/1000000)⟩, ⟨123, true, (7901/62500)⟩, ⟨28, true, (34393/250000)⟩, ⟨169, true, (146459/500000)⟩, ⟨158, true, (101511/250000)⟩, ⟨156, true, (42227/125000)⟩, ⟨378, true, (161723/500000)⟩, ⟨249, true, (221033/500000)⟩, ⟨146, false, (560517/1000000)⟩, ⟨59, true, (305599/1000000)⟩, ⟨24, true, (171159/500000)⟩, ⟨267, true, (6553/50000)⟩, ⟨126, true, (44397/200000)⟩, ⟨69, true, (357361/1000000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨278, false, (646707/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 41, 45, 46, 49, 52, 54, 57, 63, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 49, [74, 21, 71], ⟨146, true, (172853/500000)⟩⟩, ⟨.polynomial 50, [75, 21, 70], ⟨148, true, (396591/1000000)⟩⟩, ⟨.polynomial 87, [46, 68], ⟨269, true, (159053/1000000)⟩⟩, ⟨.polynomial 89, [37, 42], ⟨149, true, (132423/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [70, 85, 91, 20, 37, 66], ⟨78, false, (279961/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [71, 86, 92, 21, 28, 13, 80], ⟨457, true, (29699/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [72, 87, 93, 22, 92, 9], ⟨789, true, (45199/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [70, 81, 96, 26, 47, 82, 79], ⟨579, true, (23929/200000)⟩⟩]
def state40 : List Endpoint := [⟨579, true, (23929/200000)⟩, ⟨789, true, (45199/250000)⟩, ⟨457, true, (29699/200000)⟩, ⟨78, false, (279961/500000)⟩, ⟨149, true, (132423/1000000)⟩, ⟨269, true, (159053/1000000)⟩, ⟨148, true, (396591/1000000)⟩, ⟨146, true, (172853/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [3, 75, 96, 23, 48, 0, 36], ⟨569, true, (158461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [4, 76, 97, 24, 95, 2], ⟨689, true, (72649/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [72, 0, 54, 98, 105, 95, 41], ⟨236, true, (49901/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [73, 4, 98, 20, 106, 96, 42], ⟨237, true, (23349/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [73, 11, 55, 95, 73], ⟨126, false, (109199/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [74, 12, 56, 96, 73, 18], ⟨269, false, (79349/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [75, 13, 57, 97, 44, 94], ⟨346, true, (59601/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [76, 14, 58, 98, 23, 92], ⟨456, true, (35703/250000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (35703/250000)⟩, ⟨346, true, (59601/500000)⟩, ⟨269, false, (79349/200000)⟩, ⟨126, false, (109199/250000)⟩, ⟨237, true, (23349/200000)⟩, ⟨236, true, (49901/500000)⟩, ⟨689, true, (72649/500000)⟩, ⟨569, true, (158461/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [77, 15, 59, 99, 75, 63], ⟨156, false, (613603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [78, 16, 60, 100, 74, 67], ⟨169, false, (467483/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [25, 39, 60, 101, 103, 97, 55], ⟨368, true, (126989/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [77, 43, 41, 101, 31, 59, 105], ⟨69, true, (35807/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [78, 44, 42, 102, 101, 12, 13], ⟨679, true, (429/4000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [78, 89, 102, 48, 10, 46, 99], ⟨367, true, (6509/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [79, 90, 103, 49, 104, 58, 13], ⟨567, true, (76417/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [80, 91, 104, 50, 29, 58, 51], ⟨578, true, (56141/250000)⟩⟩]
def state42 : List Endpoint := [⟨578, true, (56141/250000)⟩, ⟨567, true, (76417/500000)⟩, ⟨367, true, (6509/62500)⟩, ⟨679, true, (429/4000)⟩, ⟨69, true, (35807/100000)⟩, ⟨368, true, (126989/1000000)⟩, ⟨169, false, (467483/1000000)⟩, ⟨156, false, (613603/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [70, 91, 46, 66, 62, 37, 53], ⟨469, true, (6031/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [80, 99, 51, 26, 55, 86], ⟨247, false, (157527/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [28, 47, 4, 11, 74, 37, 115], ⟨16, true, (179017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [29, 48, 5, 12, 59, 111, 54], ⟨126, true, (22323/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [82, 3, 106, 13, 123, 69, 40], ⟨26, true, (39287/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [74, 96, 10, 7, 29, 42, 58], ⟨469, true, (48633/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [81, 20, 108, 11, 18, 34, 111], ⟨267, true, (13181/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [14, 102, 8, 104, 124, 79, 49], ⟨37, true, (59851/250000)⟩⟩]
def state43 : List Endpoint := [⟨37, true, (59851/250000)⟩, ⟨267, true, (13181/100000)⟩, ⟨469, true, (48633/250000)⟩, ⟨26, true, (39287/250000)⟩, ⟨126, true, (22323/100000)⟩, ⟨16, true, (179017/1000000)⟩, ⟨247, false, (157527/250000)⟩, ⟨469, true, (6031/31250)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨37, true, (59851/250000)⟩, ⟨267, true, (13181/100000)⟩, ⟨469, true, (48633/250000)⟩, ⟨26, true, (39287/250000)⟩, ⟨126, true, (22323/100000)⟩, ⟨16, true, (179017/1000000)⟩, ⟨247, false, (157527/250000)⟩, ⟨578, true, (56141/250000)⟩, ⟨567, true, (76417/500000)⟩, ⟨367, true, (6509/62500)⟩, ⟨679, true, (429/4000)⟩, ⟨69, true, (35807/100000)⟩, ⟨368, true, (126989/1000000)⟩, ⟨169, false, (467483/1000000)⟩, ⟨456, true, (35703/250000)⟩, ⟨269, false, (79349/200000)⟩, ⟨126, false, (109199/250000)⟩, ⟨236, true, (49901/500000)⟩, ⟨689, true, (72649/500000)⟩, ⟨579, true, (23929/200000)⟩, ⟨457, true, (29699/200000)⟩, ⟨149, true, (132423/1000000)⟩, ⟨269, true, (159053/1000000)⟩, ⟨148, true, (396591/1000000)⟩, ⟨146, true, (172853/500000)⟩, ⟨49, true, (394087/1000000)⟩, ⟨29, true, (340981/1000000)⟩, ⟨38, true, (73771/500000)⟩, ⟨379, true, (21557/200000)⟩, ⟨268, true, (21419/200000)⟩, ⟨136, true, (151719/1000000)⟩, ⟨239, true, (156363/1000000)⟩, ⟨123, true, (7901/62500)⟩, ⟨378, false, (539197/1000000)⟩, ⟨278, false, (646707/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 22, 24, 26, 28, 29, 30, 31, 42, 44, 46, 49, 54, 57, 63, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [13, 10, 56, 59, 82, 3, 26], ⟨27, true, (77547/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [14, 11, 57, 60, 33, 18, 32], ⟨237, true, (117159/1000000)⟩⟩, ⟨.polynomial 60, [5, 82, 73], ⟨24, true, (85787/250000)⟩⟩, ⟨.polynomial 61, [2, 78, 72], ⟨29, true, (170547/500000)⟩⟩, ⟨.polynomial 62, [4, 79, 32], ⟨39, true, (440189/1000000)⟩⟩, ⟨.polynomial 63, [83, 80, 24], ⟨59, true, (61129/200000)⟩⟩, ⟨.polynomial 64, [11, 82, 64], ⟨18, true, (365017/1000000)⟩⟩, ⟨.polynomial 65, [78, 77, 21], ⟨245, true, (82203/250000)⟩⟩]
def state44 : List Endpoint := [⟨245, true, (82203/250000)⟩, ⟨18, true, (365017/1000000)⟩, ⟨59, true, (61129/200000)⟩, ⟨39, true, (440189/1000000)⟩, ⟨29, true, (170547/500000)⟩, ⟨24, true, (85787/250000)⟩, ⟨237, true, (117159/1000000)⟩, ⟨27, true, (77547/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 0, [57, 79, 12], ⟨146, false, (69909/125000)⟩⟩, ⟨.polynomial 91, [80, 31, 11], ⟨249, true, (89317/200000)⟩⟩, ⟨.polynomial 66, [14, 39, 68], ⟨128, true, (16933/40000)⟩⟩, ⟨.polynomial 92, [40, 33, 29], ⟨289, true, (205723/500000)⟩⟩, ⟨.polynomial 67, [42, 24, 70], ⟨138, true, (92927/250000)⟩⟩, ⟨.polynomial 69, [22, 25, 68], ⟨378, true, (324133/1000000)⟩⟩, ⟨.polynomial 70, [26, 80, 32], ⟨389, true, (365287/1000000)⟩⟩, ⟨.polynomial 71, [76, 23, 74], ⟨156, true, (169417/500000)⟩⟩]
def state45 : List Endpoint := [⟨156, true, (169417/500000)⟩, ⟨389, true, (365287/1000000)⟩, ⟨378, true, (324133/1000000)⟩, ⟨138, true, (92927/250000)⟩, ⟨289, true, (205723/500000)⟩, ⟨128, true, (16933/40000)⟩, ⟨249, true, (89317/200000)⟩, ⟨146, false, (69909/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 72, [77, 23, 73], ⟨158, true, (102641/250000)⟩⟩, ⟨.polynomial 73, [76, 73, 27], ⟨169, true, (1173/4000)⟩⟩, ⟨.polynomial 4, [101, 92, 14, 45, 70], ⟨28, true, (138817/1000000)⟩⟩, ⟨.polynomial 74, [102, 6, 55, 92, 72], ⟨123, true, (126819/1000000)⟩⟩, ⟨.polynomial 75, [103, 5, 15, 93, 73], ⟨239, true, (78491/500000)⟩⟩, ⟨.polynomial 9, [1, 88, 94, 89, 61], ⟨234, true, (115241/1000000)⟩⟩, ⟨.polynomial 76, [0, 46, 93, 90, 71], ⟨346, true, (14903/125000)⟩⟩, ⟨.polynomial 10, [1, 46, 95, 90, 66], ⟨248, true, (25197/200000)⟩⟩]
def state46 : List Endpoint := [⟨248, true, (25197/200000)⟩, ⟨346, true, (14903/125000)⟩, ⟨234, true, (115241/1000000)⟩, ⟨239, true, (78491/500000)⟩, ⟨123, true, (126819/1000000)⟩, ⟨28, true, (138817/1000000)⟩, ⟨169, true, (1173/4000)⟩, ⟨158, true, (102641/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 77, [88, 45, 87, 47, 59], ⟨489, true, (80389/500000)⟩⟩, ⟨.polynomial 78, [89, 85, 88, 8, 60], ⟨589, true, (153043/1000000)⟩⟩, ⟨.polynomial 79, [98, 85, 30, 88, 17], ⟨127, true, (152523/1000000)⟩⟩, ⟨.polynomial 80, [95, 86, 57, 89, 18], ⟨137, true, (17579/125000)⟩⟩, ⟨.polynomial 15, [99, 12, 98, 52, 44], ⟨456, true, (36437/250000)⟩⟩, ⟨.polynomial 93, [88, 7, 38, 101, 1, 100, 35], ⟨136, true, (152469/1000000)⟩⟩, ⟨.polynomial 24, [14, 6, 88, 22, 13, 101, 79], ⟨568, true, (63649/500000)⟩⟩, ⟨.polynomial 94, [94, 34, 25, 102, 56, 101, 46], ⟨45, true, (200859/1000000)⟩⟩]
def state47 : List Endpoint := [⟨45, true, (200859/1000000)⟩, ⟨568, true, (63649/500000)⟩, ⟨136, true, (152469/1000000)⟩, ⟨456, true, (36437/250000)⟩, ⟨137, true, (17579/125000)⟩, ⟨127, true, (152523/1000000)⟩, ⟨589, true, (153043/1000000)⟩, ⟨489, true, (80389/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 82, [55, 49, 19, 103, 99, 36, 75], ⟨268, true, (5423/50000)⟩⟩, ⟨.polynomial 26, [57, 102, 92, 23, 95, 55, 78], ⟨467, true, (16181/100000)⟩⟩, ⟨.polynomial 27, [96, 22, 91, 24, 57, 103, 79], ⟨478, true, (213393/1000000)⟩⟩, ⟨.polynomial 83, [3, 7, 55, 71, 113, 103, 76], ⟨47, true, (3837/25000)⟩⟩, ⟨.polynomial 29, [17, 102, 110, 53, 32, 48, 80], ⟨36, true, (148277/1000000)⟩⟩, ⟨.polynomial 99, [35, 58, 106, 105, 16, 99, 86], ⟨379, true, (27029/250000)⟩⟩, ⟨.polynomial 35, [107, 31, 113, 27, 34, 95, 75], ⟨27, true, (155869/1000000)⟩⟩, ⟨.polynomial 36, [120, 98, 118, 48, 75, 47, 80], ⟨67, true, (139083/1000000)⟩⟩]
def state48 : List Endpoint := [⟨67, true, (139083/1000000)⟩, ⟨27, true, (155869/1000000)⟩, ⟨379, true, (27029/250000)⟩, ⟨36, true, (148277/1000000)⟩, ⟨47, true, (3837/25000)⟩, ⟨478, true, (213393/1000000)⟩, ⟨467, true, (16181/100000)⟩, ⟨268, true, (5423/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨67, true, (139083/1000000)⟩, ⟨27, true, (155869/1000000)⟩, ⟨379, true, (27029/250000)⟩, ⟨36, true, (148277/1000000)⟩, ⟨47, true, (3837/25000)⟩, ⟨478, true, (213393/1000000)⟩, ⟨467, true, (16181/100000)⟩, ⟨268, true, (5423/50000)⟩, ⟨45, true, (200859/1000000)⟩, ⟨568, true, (63649/500000)⟩, ⟨136, true, (152469/1000000)⟩, ⟨456, true, (36437/250000)⟩, ⟨137, true, (17579/125000)⟩, ⟨127, true, (152523/1000000)⟩, ⟨589, true, (153043/1000000)⟩, ⟨489, true, (80389/500000)⟩, ⟨346, true, (14903/125000)⟩, ⟨234, true, (115241/1000000)⟩, ⟨239, true, (78491/500000)⟩, ⟨123, true, (126819/1000000)⟩, ⟨28, true, (138817/1000000)⟩, ⟨169, true, (1173/4000)⟩, ⟨158, true, (102641/250000)⟩, ⟨156, true, (169417/500000)⟩, ⟨378, true, (324133/1000000)⟩, ⟨249, true, (89317/200000)⟩, ⟨146, false, (69909/125000)⟩, ⟨245, true, (82203/250000)⟩, ⟨59, true, (61129/200000)⟩, ⟨24, true, (85787/250000)⟩, ⟨237, true, (117159/1000000)⟩, ⟨267, true, (13181/100000)⟩, ⟨469, true, (48633/250000)⟩, ⟨126, true, (22323/100000)⟩, ⟨367, true, (6509/62500)⟩, ⟨69, true, (35807/100000)⟩, ⟨269, false, (79349/200000)⟩, ⟨689, true, (72649/500000)⟩, ⟨579, true, (23929/200000)⟩, ⟨269, true, (159053/1000000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨278, false, (646707/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124934406083/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 30, 31, 32, 34, 37, 38, 41, 42, 44, 49, 51, 55, 58, 59, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 100, [89, 37, 80, 35, 20, 73, 36], ⟨38, true, (37633/250000)⟩⟩, ⟨.polynomial 39, [28, 64, 73, 77, 80, 39, 55], ⟨479, true, (74789/500000)⟩⟩, ⟨.polynomial 40, [3, 84, 78], ⟨29, true, (341869/1000000)⟩⟩, ⟨.polynomial 101, [7, 87, 72], ⟨14, true, (8487/25000)⟩⟩, ⟨.polynomial 84, [8, 86, 2], ⟨49, true, (198029/500000)⟩⟩, ⟨.polynomial 43, [83, 82, 16], ⟨245, true, (82937/250000)⟩⟩, ⟨.polynomial 44, [62, 19, 75], ⟨247, false, (629979/1000000)⟩⟩, ⟨.polynomial 45, [84, 14, 16], ⟨258, true, (164379/500000)⟩⟩]
def state49 : List Endpoint := [⟨258, true, (164379/500000)⟩, ⟨247, false, (629979/1000000)⟩, ⟨245, true, (82937/250000)⟩, ⟨49, true, (198029/500000)⟩, ⟨14, true, (8487/25000)⟩, ⟨29, true, (341869/1000000)⟩, ⟨479, true, (74789/500000)⟩, ⟨38, true, (37633/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 46, [21, 84, 71], ⟨129, true, (338523/1000000)⟩⟩, ⟨.polynomial 96, [40, 16, 71], ⟨278, true, (33327/100000)⟩⟩, ⟨.polynomial 47, [17, 49, 47], ⟨289, true, (412811/1000000)⟩⟩, ⟨.polynomial 97, [61, 23, 80], ⟨347, false, (320717/500000)⟩⟩, ⟨.polynomial 98, [28, 46, 18], ⟨347, true, (192589/500000)⟩⟩, ⟨.polynomial 86, [29, 86, 45], ⟨349, true, (101689/250000)⟩⟩, ⟨.polynomial 49, [83, 20, 80], ⟨146, true, (34781/100000)⟩⟩, ⟨.polynomial 50, [84, 20, 79], ⟨148, true, (399393/1000000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (399393/1000000)⟩, ⟨146, true, (34781/100000)⟩, ⟨349, true, (101689/250000)⟩, ⟨347, true, (192589/500000)⟩, ⟨347, false, (320717/500000)⟩, ⟨289, true, (412811/1000000)⟩, ⟨278, true, (33327/100000)⟩, ⟨129, true, (338523/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 87, [51, 77], ⟨269, true, (159369/1000000)⟩⟩, ⟨.polynomial 89, [38, 43], ⟨149, true, (13293/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [79, 94, 100, 19, 38, 75], ⟨78, false, (279859/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [80, 95, 101, 20, 27, 13, 89], ⟨457, true, (74891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [81, 96, 102, 21, 101, 9], ⟨789, true, (181321/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [79, 90, 105, 25, 49, 91, 88], ⟨579, true, (119651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [3, 84, 105, 22, 50, 0, 36], ⟨569, true, (39713/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [4, 85, 106, 23, 104, 2], ⟨689, true, (145439/1000000)⟩⟩]
def state51 : List Endpoint := [⟨689, true, (145439/1000000)⟩, ⟨569, true, (39713/250000)⟩, ⟨579, true, (119651/1000000)⟩, ⟨789, true, (181321/1000000)⟩, ⟨457, true, (74891/500000)⟩, ⟨78, false, (279859/500000)⟩, ⟨149, true, (13293/100000)⟩, ⟨269, true, (159369/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [81, 0, 59, 107, 113, 104, 42], ⟨236, true, (24967/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [81, 10, 58, 103, 81], ⟨126, false, (108673/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [82, 11, 59, 104, 81, 17], ⟨269, false, (394603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [83, 12, 60, 105, 44, 102], ⟨346, true, (119501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [84, 13, 61, 106, 82, 70], ⟨156, false, (612847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [85, 14, 62, 107, 81, 74], ⟨169, false, (116841/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [23, 36, 61, 108, 110, 104, 54], ⟨368, true, (1589/12500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [84, 40, 38, 108, 28, 59, 112], ⟨69, true, (179159/500000)⟩⟩]
def state52 : List Endpoint := [⟨69, true, (179159/500000)⟩, ⟨368, true, (1589/12500)⟩, ⟨169, false, (116841/250000)⟩, ⟨156, false, (612847/1000000)⟩, ⟨346, true, (119501/1000000)⟩, ⟨269, false, (394603/1000000)⟩, ⟨126, false, (108673/250000)⟩, ⟨236, true, (24967/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [85, 41, 39, 109, 108, 10, 11], ⟨679, true, (107361/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [85, 96, 109, 46, 8, 43, 106], ⟨367, true, (52141/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [86, 97, 110, 47, 111, 57, 11], ⟨567, true, (76591/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [87, 98, 111, 48, 27, 57, 49], ⟨578, true, (22673/100000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [77, 98, 43, 67, 61, 34, 51], ⟨469, true, (194571/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [87, 106, 49, 24, 54, 93], ⟨247, false, (314753/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [26, 44, 4, 10, 81, 34, 122], ⟨16, true, (22499/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [27, 45, 5, 11, 58, 118, 52], ⟨126, true, (223817/1000000)⟩⟩]
def state53 : List Endpoint := [⟨126, true, (223817/1000000)⟩, ⟨16, true, (22499/125000)⟩, ⟨247, false, (314753/500000)⟩, ⟨469, true, (194571/1000000)⟩, ⟨578, true, (22673/100000)⟩, ⟨567, true, (76591/500000)⟩, ⟨367, true, (52141/500000)⟩, ⟨679, true, (107361/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨126, true, (223817/1000000)⟩, ⟨16, true, (22499/125000)⟩, ⟨247, false, (314753/500000)⟩, ⟨469, true, (194571/1000000)⟩, ⟨578, true, (22673/100000)⟩, ⟨567, true, (76591/500000)⟩, ⟨367, true, (52141/500000)⟩, ⟨679, true, (107361/1000000)⟩, ⟨69, true, (179159/500000)⟩, ⟨368, true, (1589/12500)⟩, ⟨169, false, (116841/250000)⟩, ⟨156, false, (612847/1000000)⟩, ⟨346, true, (119501/1000000)⟩, ⟨269, false, (394603/1000000)⟩, ⟨126, false, (108673/250000)⟩, ⟨236, true, (24967/250000)⟩, ⟨689, true, (145439/1000000)⟩, ⟨579, true, (119651/1000000)⟩, ⟨457, true, (74891/500000)⟩, ⟨149, true, (13293/100000)⟩, ⟨269, true, (159369/1000000)⟩, ⟨148, true, (399393/1000000)⟩, ⟨146, true, (34781/100000)⟩, ⟨349, true, (101689/250000)⟩, ⟨278, true, (33327/100000)⟩, ⟨245, true, (82937/250000)⟩, ⟨49, true, (198029/500000)⟩, ⟨29, true, (341869/1000000)⟩, ⟨479, true, (74789/500000)⟩, ⟨38, true, (37633/250000)⟩, ⟨379, true, (27029/250000)⟩, ⟨36, true, (148277/1000000)⟩, ⟨268, true, (5423/50000)⟩, ⟨136, true, (152469/1000000)⟩, ⟨489, true, (80389/500000)⟩, ⟨239, true, (78491/500000)⟩, ⟨123, true, (126819/1000000)⟩, ⟨24, true, (85787/250000)⟩, ⟨237, true, (117159/1000000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨134, false, (875065593917/1000000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 30, 34, 35, 37, 38, 39, 42, 43, 47, 50, 55, 58, 59, 69, 70, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [47, 3, 70, 12, 86, 37, 27], ⟨26, true, (157461/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [40, 61, 10, 7, 24, 29, 35], ⟨469, true, (196101/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [46, 18, 72, 11, 40, 26, 75], ⟨267, true, (33051/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [14, 67, 8, 69, 88, 44, 34], ⟨37, true, (9597/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [14, 11, 65, 68, 40, 19, 39], ⟨237, true, (7339/62500)⟩⟩, ⟨.polynomial 60, [4, 89, 80], ⟨24, true, (343461/1000000)⟩⟩, ⟨.polynomial 62, [2, 85, 36], ⟨39, true, (441041/1000000)⟩⟩, ⟨.polynomial 63, [89, 86, 24], ⟨59, true, (305651/1000000)⟩⟩]
def state54 : List Endpoint := [⟨59, true, (305651/1000000)⟩, ⟨39, true, (441041/1000000)⟩, ⟨24, true, (343461/1000000)⟩, ⟨237, true, (7339/62500)⟩, ⟨37, true, (9597/40000)⟩, ⟨267, true, (33051/250000)⟩, ⟨469, true, (196101/1000000)⟩, ⟨26, true, (157461/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 64, [9, 88, 71], ⟨18, true, (45749/125000)⟩⟩, ⟨.polynomial 0, [63, 84, 9], ⟨146, false, (111737/200000)⟩⟩, ⟨.polynomial 91, [85, 30, 8], ⟨249, true, (44847/100000)⟩⟩, ⟨.polynomial 66, [11, 43, 74], ⟨128, true, (425277/1000000)⟩⟩, ⟨.polynomial 92, [44, 32, 28], ⟨289, true, (103317/250000)⟩⟩, ⟨.polynomial 67, [46, 22, 76], ⟨138, true, (372589/1000000)⟩⟩, ⟨.polynomial 69, [20, 23, 74], ⟨378, true, (162201/500000)⟩⟩, ⟨.polynomial 70, [24, 85, 31], ⟨389, true, (365559/1000000)⟩⟩]
def state55 : List Endpoint := [⟨389, true, (365559/1000000)⟩, ⟨378, true, (162201/500000)⟩, ⟨138, true, (372589/1000000)⟩, ⟨289, true, (103317/250000)⟩, ⟨128, true, (425277/1000000)⟩, ⟨249, true, (44847/100000)⟩, ⟨146, false, (111737/200000)⟩, ⟨18, true, (45749/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 71, [82, 21, 80], ⟨156, true, (169591/500000)⟩⟩, ⟨.polynomial 72, [83, 21, 79], ⟨158, true, (41273/100000)⟩⟩, ⟨.polynomial 73, [82, 79, 25], ⟨169, true, (293361/1000000)⟩⟩, ⟨.polynomial 4, [105, 97, 46, 48, 76], ⟨28, true, (14019/100000)⟩⟩, ⟨.polynomial 74, [106, 6, 61, 97, 78], ⟨123, true, (126991/1000000)⟩⟩, ⟨.polynomial 75, [107, 5, 14, 98, 79], ⟨239, true, (78601/500000)⟩⟩, ⟨.polynomial 9, [1, 93, 99, 94, 67], ⟨234, true, (23053/200000)⟩⟩, ⟨.polynomial 76, [0, 45, 98, 95, 77], ⟨346, true, (119511/1000000)⟩⟩]
def state56 : List Endpoint := [⟨346, true, (119511/1000000)⟩, ⟨234, true, (23053/200000)⟩, ⟨239, true, (78601/500000)⟩, ⟨123, true, (126991/1000000)⟩, ⟨28, true, (14019/100000)⟩, ⟨169, true, (293361/1000000)⟩, ⟨158, true, (41273/100000)⟩, ⟨156, true, (169591/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 10, [1, 45, 100, 95, 72], ⟨248, true, (25273/200000)⟩⟩, ⟨.polynomial 102, [50, 44, 101, 93, 78], ⟨145, true, (783/6250)⟩⟩, ⟨.polynomial 77, [95, 45, 94, 47, 66], ⟨489, true, (20223/125000)⟩⟩, ⟨.polynomial 78, [96, 92, 95, 9, 67], ⟨589, true, (76851/500000)⟩⟩, ⟨.polynomial 79, [104, 92, 28, 95, 18], ⟨127, true, (152781/1000000)⟩⟩, ⟨.polynomial 80, [101, 93, 62, 96, 19], ⟨137, true, (28181/200000)⟩⟩, ⟨.polynomial 15, [105, 13, 104, 52, 44], ⟨456, true, (73489/500000)⟩⟩, ⟨.polynomial 93, [95, 8, 37, 107, 1, 106, 33], ⟨136, true, (152811/1000000)⟩⟩]
def state57 : List Endpoint := [⟨136, true, (152811/1000000)⟩, ⟨456, true, (73489/500000)⟩, ⟨137, true, (28181/200000)⟩, ⟨127, true, (152781/1000000)⟩, ⟨589, true, (76851/500000)⟩, ⟨489, true, (20223/125000)⟩, ⟨145, true, (783/6250)⟩, ⟨248, true, (25273/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 24, [15, 7, 95, 57, 14, 107, 86], ⟨568, true, (128037/1000000)⟩⟩, ⟨.polynomial 94, [101, 32, 25, 108, 59, 107, 46], ⟨45, true, (202489/1000000)⟩⟩, ⟨.polynomial 82, [55, 49, 20, 109, 105, 34, 82], ⟨268, true, (21793/200000)⟩⟩, ⟨.polynomial 26, [57, 108, 99, 24, 102, 55, 85], ⟨467, true, (81271/500000)⟩⟩, ⟨.polynomial 27, [103, 23, 98, 25, 57, 109, 86], ⟨478, true, (429/2000)⟩⟩, ⟨.polynomial 83, [3, 7, 55, 78, 119, 109, 83], ⟨47, true, (19277/125000)⟩⟩, ⟨.polynomial 29, [18, 108, 116, 53, 65, 47, 87], ⟨36, true, (37163/250000)⟩⟩, ⟨.polynomial 99, [34, 58, 112, 111, 17, 106, 93], ⟨379, true, (108247/1000000)⟩⟩]
def state58 : List Endpoint := [⟨379, true, (108247/1000000)⟩, ⟨36, true, (37163/250000)⟩, ⟨47, true, (19277/125000)⟩, ⟨478, true, (429/2000)⟩, ⟨467, true, (81271/500000)⟩, ⟨268, true, (21793/200000)⟩, ⟨45, true, (202489/1000000)⟩, ⟨568, true, (128037/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨379, true, (108247/1000000)⟩, ⟨36, true, (37163/250000)⟩, ⟨47, true, (19277/125000)⟩, ⟨478, true, (429/2000)⟩, ⟨467, true, (81271/500000)⟩, ⟨268, true, (21793/200000)⟩, ⟨45, true, (202489/1000000)⟩, ⟨568, true, (128037/1000000)⟩, ⟨136, true, (152811/1000000)⟩, ⟨456, true, (73489/500000)⟩, ⟨137, true, (28181/200000)⟩, ⟨127, true, (152781/1000000)⟩, ⟨589, true, (76851/500000)⟩, ⟨489, true, (20223/125000)⟩, ⟨145, true, (783/6250)⟩, ⟨346, true, (119511/1000000)⟩, ⟨234, true, (23053/200000)⟩, ⟨239, true, (78601/500000)⟩, ⟨123, true, (126991/1000000)⟩, ⟨28, true, (14019/100000)⟩, ⟨169, true, (293361/1000000)⟩, ⟨158, true, (41273/100000)⟩, ⟨156, true, (169591/500000)⟩, ⟨378, true, (162201/500000)⟩, ⟨128, true, (425277/1000000)⟩, ⟨146, false, (111737/200000)⟩, ⟨18, true, (45749/125000)⟩, ⟨59, true, (305651/1000000)⟩, ⟨24, true, (343461/1000000)⟩, ⟨237, true, (7339/62500)⟩, ⟨267, true, (33051/250000)⟩, ⟨469, true, (196101/1000000)⟩, ⟨126, true, (223817/1000000)⟩, ⟨247, false, (314753/500000)⟩, ⟨567, true, (76591/500000)⟩, ⟨367, true, (52141/500000)⟩, ⟨69, true, (179159/500000)⟩, ⟨269, false, (394603/1000000)⟩, ⟨689, true, (145439/1000000)⟩, ⟨579, true, (119651/1000000)⟩, ⟨269, true, (159369/1000000)⟩, ⟨245, true, (82937/250000)⟩, ⟨29, true, (341869/1000000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨14, false, (371009/500000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 30, 31, 32, 34, 35, 37, 38, 40, 42, 45, 46, 48, 53, 56, 57, 60, 65, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 35, [76, 26, 82, 24, 42, 65, 46], ⟨27, true, (7819/50000)⟩⟩, ⟨.polynomial 36, [89, 68, 87, 36, 46, 35, 51], ⟨67, true, (69619/500000)⟩⟩, ⟨.polynomial 100, [91, 40, 82, 38, 21, 75, 39], ⟨38, true, (30353/200000)⟩⟩, ⟨.polynomial 39, [44, 67, 17, 79, 82, 42, 58], ⟨479, true, (37487/250000)⟩⟩, ⟨.polynomial 40, [3, 86, 80], ⟨29, true, (17119/50000)⟩⟩, ⟨.polynomial 101, [7, 89, 75], ⟨14, true, (42527/125000)⟩⟩, ⟨.polynomial 84, [8, 88, 2], ⟨49, true, (99291/250000)⟩⟩, ⟨.polynomial 43, [85, 84, 16], ⟨245, true, (166489/500000)⟩⟩]
def state59 : List Endpoint := [⟨245, true, (166489/500000)⟩, ⟨49, true, (99291/250000)⟩, ⟨14, true, (42527/125000)⟩, ⟨29, true, (17119/50000)⟩, ⟨479, true, (37487/250000)⟩, ⟨38, true, (30353/200000)⟩, ⟨67, true, (69619/500000)⟩, ⟨27, true, (7819/50000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 45, [85, 13, 15], ⟨258, true, (165001/500000)⟩⟩, ⟨.polynomial 46, [20, 85, 73], ⟨129, true, (338781/1000000)⟩⟩, ⟨.polynomial 96, [40, 15, 73], ⟨278, true, (334169/1000000)⟩⟩, ⟨.polynomial 47, [16, 51, 49], ⟨289, true, (413773/1000000)⟩⟩, ⟨.polynomial 98, [27, 47, 16], ⟨347, true, (77267/200000)⟩⟩, ⟨.polynomial 86, [28, 86, 44], ⟨349, true, (102153/250000)⟩⟩, ⟨.polynomial 49, [84, 18, 81], ⟨146, true, (174271/500000)⟩⟩, ⟨.polynomial 50, [85, 18, 80], ⟨148, true, (801/2000)⟩⟩]
def state60 : List Endpoint := [⟨148, true, (801/2000)⟩, ⟨146, true, (174271/500000)⟩, ⟨349, true, (102153/250000)⟩, ⟨347, true, (77267/200000)⟩, ⟨289, true, (413773/1000000)⟩, ⟨278, true, (334169/1000000)⟩, ⟨129, true, (338781/1000000)⟩, ⟨258, true, (165001/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 87, [52, 78], ⟨269, true, (159479/1000000)⟩⟩, ⟨.polynomial 89, [37, 42], ⟨149, true, (133149/1000000)⟩⟩, ⟨.polynomial 57, [32], ⟨134, false, (5467/6250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [81, 95, 101, 18, 38, 77], ⟨78, false, (559493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [82, 96, 102, 19, 26, 12, 91], ⟨457, true, (601/4000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [83, 97, 103, 20, 102, 9], ⟨789, true, (181479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [81, 92, 106, 24, 49, 93, 90], ⟨579, true, (29913/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [3, 86, 106, 21, 50, 0, 35], ⟨569, true, (79521/500000)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (79521/500000)⟩, ⟨579, true, (29913/250000)⟩, ⟨789, true, (181479/1000000)⟩, ⟨457, true, (601/4000)⟩, ⟨78, false, (559493/1000000)⟩, ⟨134, false, (5467/6250)⟩, ⟨149, true, (133149/1000000)⟩, ⟨269, true, (159479/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [4, 87, 107, 22, 105, 2], ⟨689, true, (145523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [83, 0, 61, 108, 114, 105, 42], ⟨236, true, (24973/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [83, 11, 58, 104, 83], ⟨126, false, (10849/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [84, 12, 59, 105, 83, 17], ⟨269, false, (7877/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [85, 13, 60, 106, 44, 103], ⟨346, true, (119607/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [86, 14, 61, 107, 84, 73], ⟨156, false, (612491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [87, 15, 62, 108, 83, 77], ⟨169, false, (116827/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [64, 35, 61, 109, 111, 105, 54], ⟨368, true, (63593/500000)⟩⟩]
def state62 : List Endpoint := [⟨368, true, (63593/500000)⟩, ⟨169, false, (116827/250000)⟩, ⟨156, false, (612491/1000000)⟩, ⟨346, true, (119607/1000000)⟩, ⟨269, false, (7877/20000)⟩, ⟨126, false, (10849/25000)⟩, ⟨236, true, (24973/250000)⟩, ⟨689, true, (145523/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [86, 39, 37, 109, 27, 59, 113], ⟨69, true, (179221/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [87, 40, 38, 110, 109, 10, 11], ⟨679, true, (107397/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [87, 98, 110, 45, 8, 42, 107], ⟨367, true, (20869/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [88, 99, 111, 46, 112, 57, 11], ⟨567, true, (6133/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [89, 100, 112, 47, 27, 57, 48], ⟨578, true, (45549/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [18, 107, 47, 24, 53, 94], ⟨247, false, (629133/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [19, 108, 48, 25, 19], ⟨347, false, (128163/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [0, 43, 4, 10, 84, 33, 123], ⟨16, true, (180433/1000000)⟩⟩]
def state63 : List Endpoint := [⟨16, true, (180433/1000000)⟩, ⟨347, false, (128163/200000)⟩, ⟨247, false, (629133/1000000)⟩, ⟨578, true, (45549/200000)⟩, ⟨567, true, (6133/40000)⟩, ⟨367, true, (20869/200000)⟩, ⟨679, true, (107397/1000000)⟩, ⟨69, true, (179221/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨16, true, (180433/1000000)⟩, ⟨347, false, (128163/200000)⟩, ⟨247, false, (629133/1000000)⟩, ⟨578, true, (45549/200000)⟩, ⟨567, true, (6133/40000)⟩, ⟨367, true, (20869/200000)⟩, ⟨679, true, (107397/1000000)⟩, ⟨69, true, (179221/500000)⟩, ⟨368, true, (63593/500000)⟩, ⟨169, false, (116827/250000)⟩, ⟨156, false, (612491/1000000)⟩, ⟨346, true, (119607/1000000)⟩, ⟨269, false, (7877/20000)⟩, ⟨126, false, (10849/25000)⟩, ⟨236, true, (24973/250000)⟩, ⟨689, true, (145523/1000000)⟩, ⟨579, true, (29913/250000)⟩, ⟨457, true, (601/4000)⟩, ⟨134, false, (5467/6250)⟩, ⟨149, true, (133149/1000000)⟩, ⟨269, true, (159479/1000000)⟩, ⟨148, true, (801/2000)⟩, ⟨146, true, (174271/500000)⟩, ⟨349, true, (102153/250000)⟩, ⟨278, true, (334169/1000000)⟩, ⟨245, true, (166489/500000)⟩, ⟨49, true, (99291/250000)⟩, ⟨29, true, (17119/50000)⟩, ⟨479, true, (37487/250000)⟩, ⟨38, true, (30353/200000)⟩, ⟨379, true, (108247/1000000)⟩, ⟨36, true, (37163/250000)⟩, ⟨467, true, (81271/500000)⟩, ⟨268, true, (21793/200000)⟩, ⟨136, true, (152811/1000000)⟩, ⟨127, true, (152781/1000000)⟩, ⟨489, true, (20223/125000)⟩, ⟨239, true, (78601/500000)⟩, ⟨123, true, (126991/1000000)⟩, ⟨24, true, (343461/1000000)⟩, ⟨237, true, (7339/62500)⟩, ⟨469, true, (196101/1000000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 25, 26, 29, 32, 33, 35, 36, 37, 40, 41, 44, 45, 48, 51, 53, 57, 58, 68, 69, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [1, 32, 5, 11, 38, 77, 35], ⟨126, true, (224131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [51, 42, 72, 12, 88, 40, 28], ⟨26, true, (157603/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [44, 63, 10, 7, 25, 30, 38], ⟨469, true, (49213/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [50, 18, 74, 11, 43, 27, 77], ⟨267, true, (132393/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [14, 69, 8, 71, 90, 48, 35], ⟨37, true, (240233/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [14, 11, 67, 70, 43, 19, 42], ⟨237, true, (4701/40000)⟩⟩, ⟨.polynomial 60, [4, 91, 82], ⟨24, true, (343603/1000000)⟩⟩, ⟨.polynomial 62, [2, 87, 37], ⟨39, true, (11037/25000)⟩⟩]
def state64 : List Endpoint := [⟨39, true, (11037/25000)⟩, ⟨24, true, (343603/1000000)⟩, ⟨237, true, (4701/40000)⟩, ⟨37, true, (240233/1000000)⟩, ⟨267, true, (132393/1000000)⟩, ⟨469, true, (49213/250000)⟩, ⟨26, true, (157603/1000000)⟩, ⟨126, true, (224131/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 63, [91, 88, 24], ⟨59, true, (76413/250000)⟩⟩, ⟨.polynomial 64, [9, 90, 73], ⟨18, true, (366433/1000000)⟩⟩, ⟨.polynomial 0, [66, 86, 9], ⟨146, false, (558371/1000000)⟩⟩, ⟨.polynomial 91, [87, 31, 8], ⟨249, true, (449331/1000000)⟩⟩, ⟨.polynomial 66, [11, 45, 76], ⟨128, true, (26631/62500)⟩⟩, ⟨.polynomial 92, [46, 33, 28], ⟨289, true, (413967/1000000)⟩⟩, ⟨.polynomial 67, [48, 22, 78], ⟨138, true, (372997/1000000)⟩⟩, ⟨.polynomial 69, [20, 23, 76], ⟨378, true, (324531/1000000)⟩⟩]
def state65 : List Endpoint := [⟨378, true, (324531/1000000)⟩, ⟨138, true, (372997/1000000)⟩, ⟨289, true, (413967/1000000)⟩, ⟨128, true, (26631/62500)⟩, ⟨249, true, (449331/1000000)⟩, ⟨146, false, (558371/1000000)⟩, ⟨18, true, (366433/1000000)⟩, ⟨59, true, (76413/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 70, [24, 87, 31], ⟨389, true, (365709/1000000)⟩⟩, ⟨.polynomial 71, [84, 21, 82], ⟨156, true, (13573/40000)⟩⟩, ⟨.polynomial 72, [85, 21, 81], ⟨158, true, (82749/200000)⟩⟩, ⟨.polynomial 73, [84, 81, 25], ⟨169, true, (293397/1000000)⟩⟩, ⟨.polynomial 4, [107, 99, 47, 49, 78], ⟨28, true, (140793/1000000)⟩⟩, ⟨.polynomial 74, [108, 6, 65, 99, 80], ⟨123, true, (12707/100000)⟩⟩, ⟨.polynomial 75, [109, 5, 14, 100, 81], ⟨239, true, (39329/250000)⟩⟩, ⟨.polynomial 9, [1, 95, 101, 96, 71], ⟨234, true, (28819/250000)⟩⟩]
def state66 : List Endpoint := [⟨234, true, (28819/250000)⟩, ⟨239, true, (39329/250000)⟩, ⟨123, true, (12707/100000)⟩, ⟨28, true, (140793/1000000)⟩, ⟨169, true, (293397/1000000)⟩, ⟨158, true, (82749/200000)⟩, ⟨156, true, (13573/40000)⟩, ⟨389, true, (365709/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 76, [0, 46, 100, 97, 80], ⟨346, true, (29903/250000)⟩⟩, ⟨.polynomial 10, [1, 46, 102, 97, 43], ⟨248, true, (63283/500000)⟩⟩, ⟨.polynomial 102, [51, 45, 103, 95, 81], ⟨145, true, (125553/1000000)⟩⟩, ⟨.polynomial 77, [97, 46, 96, 48, 70], ⟨489, true, (162187/1000000)⟩⟩, ⟨.polynomial 78, [98, 94, 97, 9, 71], ⟨589, true, (15401/100000)⟩⟩, ⟨.polynomial 79, [106, 94, 28, 97, 18], ⟨127, true, (3823/25000)⟩⟩, ⟨.polynomial 80, [103, 95, 64, 98, 19], ⟨137, true, (141041/1000000)⟩⟩, ⟨.polynomial 15, [107, 13, 106, 53, 44], ⟨456, true, (147413/1000000)⟩⟩]
def state67 : List Endpoint := [⟨456, true, (147413/1000000)⟩, ⟨137, true, (141041/1000000)⟩, ⟨127, true, (3823/25000)⟩, ⟨589, true, (15401/100000)⟩, ⟨489, true, (162187/1000000)⟩, ⟨145, true, (125553/1000000)⟩, ⟨248, true, (63283/500000)⟩, ⟨346, true, (29903/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 93, [97, 8, 37, 109, 1, 108, 34], ⟨136, true, (4781/31250)⟩⟩, ⟨.polynomial 24, [15, 7, 97, 58, 14, 109, 89], ⟨568, true, (64187/500000)⟩⟩, ⟨.polynomial 94, [103, 32, 25, 110, 60, 109, 46], ⟨45, true, (203171/1000000)⟩⟩, ⟨.polynomial 82, [56, 49, 20, 111, 107, 34, 53], ⟨268, true, (109223/1000000)⟩⟩, ⟨.polynomial 26, [58, 110, 101, 24, 104, 56, 88], ⟨467, true, (10177/62500)⟩⟩, ⟨.polynomial 27, [105, 23, 100, 25, 58, 111, 89], ⟨478, true, (107477/500000)⟩⟩, ⟨.polynomial 83, [3, 7, 55, 82, 121, 111, 87], ⟨47, true, (154507/1000000)⟩⟩, ⟨.polynomial 29, [18, 110, 118, 53, 66, 47, 90], ⟨36, true, (148841/1000000)⟩⟩]
def state68 : List Endpoint := [⟨36, true, (148841/1000000)⟩, ⟨47, true, (154507/1000000)⟩, ⟨478, true, (107477/500000)⟩, ⟨467, true, (10177/62500)⟩, ⟨268, true, (109223/1000000)⟩, ⟨45, true, (203171/1000000)⟩, ⟨568, true, (64187/500000)⟩, ⟨136, true, (4781/31250)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨36, true, (148841/1000000)⟩, ⟨47, true, (154507/1000000)⟩, ⟨478, true, (107477/500000)⟩, ⟨467, true, (10177/62500)⟩, ⟨268, true, (109223/1000000)⟩, ⟨45, true, (203171/1000000)⟩, ⟨568, true, (64187/500000)⟩, ⟨136, true, (4781/31250)⟩, ⟨456, true, (147413/1000000)⟩, ⟨137, true, (141041/1000000)⟩, ⟨127, true, (3823/25000)⟩, ⟨589, true, (15401/100000)⟩, ⟨489, true, (162187/1000000)⟩, ⟨145, true, (125553/1000000)⟩, ⟨346, true, (29903/250000)⟩, ⟨234, true, (28819/250000)⟩, ⟨239, true, (39329/250000)⟩, ⟨123, true, (12707/100000)⟩, ⟨28, true, (140793/1000000)⟩, ⟨169, true, (293397/1000000)⟩, ⟨158, true, (82749/200000)⟩, ⟨156, true, (13573/40000)⟩, ⟨378, true, (324531/1000000)⟩, ⟨128, true, (26631/62500)⟩, ⟨146, false, (558371/1000000)⟩, ⟨18, true, (366433/1000000)⟩, ⟨59, true, (76413/250000)⟩, ⟨24, true, (343603/1000000)⟩, ⟨237, true, (4701/40000)⟩, ⟨267, true, (132393/1000000)⟩, ⟨469, true, (49213/250000)⟩, ⟨126, true, (224131/1000000)⟩, ⟨247, false, (629133/1000000)⟩, ⟨567, true, (6133/40000)⟩, ⟨367, true, (20869/200000)⟩, ⟨69, true, (179221/500000)⟩, ⟨269, false, (7877/20000)⟩, ⟨689, true, (145523/1000000)⟩, ⟨579, true, (29913/250000)⟩, ⟨149, true, (133149/1000000)⟩, ⟨269, true, (159479/1000000)⟩, ⟨245, true, (166489/500000)⟩, ⟨29, true, (17119/50000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨149, false, (463101/1000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 29, 30, 31, 33, 34, 36, 37, 39, 42, 44, 45, 47, 52, 55, 56, 59, 60, 65, 67, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 99, [28, 39, 75, 74, 16, 69, 57], ⟨379, true, (6769/62500)⟩⟩, ⟨.polynomial 35, [76, 26, 82, 24, 43, 65, 47], ⟨27, true, (9789/62500)⟩⟩, ⟨.polynomial 36, [89, 68, 87, 36, 47, 35, 52], ⟨67, true, (139303/1000000)⟩⟩, ⟨.polynomial 100, [91, 40, 82, 38, 21, 75, 39], ⟨38, true, (152247/1000000)⟩⟩, ⟨.polynomial 39, [45, 67, 17, 79, 82, 42, 59], ⟨479, true, (30023/200000)⟩⟩, ⟨.polynomial 40, [3, 86, 80], ⟨29, true, (10707/31250)⟩⟩, ⟨.polynomial 101, [7, 89, 75], ⟨14, true, (340507/1000000)⟩⟩, ⟨.polynomial 84, [8, 88, 2], ⟨49, true, (198811/500000)⟩⟩]
def state69 : List Endpoint := [⟨49, true, (198811/500000)⟩, ⟨14, true, (340507/1000000)⟩, ⟨29, true, (10707/31250)⟩, ⟨479, true, (30023/200000)⟩, ⟨38, true, (152247/1000000)⟩, ⟨67, true, (139303/1000000)⟩, ⟨27, true, (9789/62500)⟩, ⟨379, true, (6769/62500)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 43, [85, 84, 16], ⟨245, true, (333413/1000000)⟩⟩, ⟨.polynomial 45, [85, 13, 15], ⟨258, true, (330597/1000000)⟩⟩, ⟨.polynomial 46, [20, 85, 73], ⟨129, true, (8473/25000)⟩⟩, ⟨.polynomial 96, [40, 15, 73], ⟨278, true, (41827/125000)⟩⟩, ⟨.polynomial 47, [16, 52, 49], ⟨289, true, (16569/40000)⟩⟩, ⟨.polynomial 98, [27, 47, 16], ⟨347, true, (386789/1000000)⟩⟩, ⟨.polynomial 86, [28, 86, 44], ⟨349, true, (51183/125000)⟩⟩, ⟨.polynomial 49, [84, 18, 81], ⟨146, true, (10901/31250)⟩⟩]
def state70 : List Endpoint := [⟨146, true, (10901/31250)⟩, ⟨349, true, (51183/125000)⟩, ⟨347, true, (386789/1000000)⟩, ⟨289, true, (16569/40000)⟩, ⟨278, true, (41827/125000)⟩, ⟨129, true, (8473/25000)⟩, ⟨258, true, (330597/1000000)⟩, ⟨245, true, (333413/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 50, [85, 18, 80], ⟨148, true, (200477/500000)⟩⟩, ⟨.polynomial 87, [52, 78], ⟨269, true, (79767/500000)⟩⟩, ⟨.polynomial 89, [37, 42], ⟨149, true, (26651/200000)⟩⟩, ⟨.polynomial 57, [32], ⟨134, false, (874447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [81, 95, 101, 18, 38, 78], ⟨78, false, (279697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [82, 96, 102, 19, 26, 12, 91], ⟨457, true, (150433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [83, 97, 103, 20, 102, 9], ⟨789, true, (181553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [2, 85, 105, 20, 49, 61, 34], ⟨569, true, (15913/100000)⟩⟩]
def state71 : List Endpoint := [⟨569, true, (15913/100000)⟩, ⟨789, true, (181553/1000000)⟩, ⟨457, true, (150433/1000000)⟩, ⟨78, false, (279697/500000)⟩, ⟨134, false, (874447/1000000)⟩, ⟨149, true, (26651/200000)⟩, ⟨269, true, (79767/500000)⟩, ⟨148, true, (200477/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [3, 86, 106, 21, 104, 1], ⟨689, true, (145561/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [83, 0, 60, 107, 113, 104, 41], ⟨236, true, (1561/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [83, 10, 57, 103, 83], ⟨126, false, (43367/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [84, 11, 58, 104, 83, 16], ⟨269, false, (98387/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [85, 12, 59, 105, 43, 102], ⟨346, true, (2393/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [86, 13, 60, 106, 84, 73], ⟨156, false, (612301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [87, 14, 61, 107, 83, 77], ⟨169, false, (233639/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 34, 60, 108, 110, 104, 53], ⟨368, true, (5089/40000)⟩⟩]
def state72 : List Endpoint := [⟨368, true, (5089/40000)⟩, ⟨169, false, (233639/500000)⟩, ⟨156, false, (612301/1000000)⟩, ⟨346, true, (2393/20000)⟩, ⟨269, false, (98387/250000)⟩, ⟨126, false, (43367/100000)⟩, ⟨236, true, (1561/15625)⟩, ⟨689, true, (145561/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [86, 38, 36, 108, 26, 58, 112], ⟨69, true, (358499/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [87, 39, 37, 109, 108, 71, 10], ⟨679, true, (21483/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [87, 97, 109, 44, 8, 41, 106], ⟨367, true, (52189/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [88, 98, 110, 45, 111, 56, 11], ⟨567, true, (153391/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [89, 99, 111, 46, 26, 56, 47], ⟨578, true, (114111/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [17, 106, 46, 23, 52, 94], ⟨247, false, (628919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [18, 107, 47, 24, 18], ⟨347, false, (320203/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [0, 42, 4, 10, 84, 32, 122], ⟨16, true, (180633/1000000)⟩⟩]
def state73 : List Endpoint := [⟨16, true, (180633/1000000)⟩, ⟨347, false, (320203/500000)⟩, ⟨247, false, (628919/1000000)⟩, ⟨578, true, (114111/500000)⟩, ⟨567, true, (153391/1000000)⟩, ⟨367, true, (52189/500000)⟩, ⟨679, true, (21483/200000)⟩, ⟨69, true, (358499/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨16, true, (180633/1000000)⟩, ⟨347, false, (320203/500000)⟩, ⟨247, false, (628919/1000000)⟩, ⟨578, true, (114111/500000)⟩, ⟨567, true, (153391/1000000)⟩, ⟨367, true, (52189/500000)⟩, ⟨679, true, (21483/200000)⟩, ⟨69, true, (358499/1000000)⟩, ⟨368, true, (5089/40000)⟩, ⟨169, false, (233639/500000)⟩, ⟨156, false, (612301/1000000)⟩, ⟨346, true, (2393/20000)⟩, ⟨269, false, (98387/250000)⟩, ⟨126, false, (43367/100000)⟩, ⟨236, true, (1561/15625)⟩, ⟨689, true, (145561/1000000)⟩, ⟨457, true, (150433/1000000)⟩, ⟨134, false, (874447/1000000)⟩, ⟨149, true, (26651/200000)⟩, ⟨269, true, (79767/500000)⟩, ⟨148, true, (200477/500000)⟩, ⟨146, true, (10901/31250)⟩, ⟨349, true, (51183/125000)⟩, ⟨278, true, (41827/125000)⟩, ⟨245, true, (333413/1000000)⟩, ⟨49, true, (198811/500000)⟩, ⟨29, true, (10707/31250)⟩, ⟨479, true, (30023/200000)⟩, ⟨38, true, (152247/1000000)⟩, ⟨379, true, (6769/62500)⟩, ⟨36, true, (148841/1000000)⟩, ⟨467, true, (10177/62500)⟩, ⟨268, true, (109223/1000000)⟩, ⟨136, true, (4781/31250)⟩, ⟨127, true, (3823/25000)⟩, ⟨489, true, (162187/1000000)⟩, ⟨239, true, (39329/250000)⟩, ⟨123, true, (12707/100000)⟩, ⟨59, true, (76413/250000)⟩, ⟨24, true, (343603/1000000)⟩, ⟨237, true, (4701/40000)⟩, ⟨469, true, (49213/250000)⟩, ⟨579, true, (29913/250000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨289, false, (105787638123/125000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24, 25, 28, 31, 32, 34, 35, 36, 39, 40, 43, 44, 47, 50, 52, 56, 57, 66, 67, 68, 70, 78, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [1, 31, 5, 11, 37, 77, 34], ⟨126, true, (112151/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [51, 42, 72, 12, 88, 40, 27], ⟨26, true, (157667/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [45, 63, 10, 7, 24, 29, 37], ⟨469, true, (3081/15625)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [50, 18, 74, 11, 43, 26, 77], ⟨267, true, (132479/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [14, 69, 8, 71, 90, 49, 34], ⟨37, true, (60097/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [14, 11, 67, 70, 42, 19, 41], ⟨237, true, (4703/40000)⟩⟩, ⟨.polynomial 60, [4, 91, 82], ⟨24, true, (343667/1000000)⟩⟩, ⟨.polynomial 62, [2, 87, 36], ⟨39, true, (110423/250000)⟩⟩]
def state74 : List Endpoint := [⟨39, true, (110423/250000)⟩, ⟨24, true, (343667/1000000)⟩, ⟨237, true, (4703/40000)⟩, ⟨37, true, (60097/250000)⟩, ⟨267, true, (132479/1000000)⟩, ⟨469, true, (3081/15625)⟩, ⟨26, true, (157667/1000000)⟩, ⟨126, true, (112151/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 64, [8, 89, 72], ⟨18, true, (366633/1000000)⟩⟩, ⟨.polynomial 0, [65, 85, 8], ⟨146, false, (2791/5000)⟩⟩, ⟨.polynomial 91, [86, 29, 7], ⟨249, true, (224859/500000)⟩⟩, ⟨.polynomial 66, [10, 43, 75], ⟨128, true, (17061/40000)⟩⟩, ⟨.polynomial 92, [44, 31, 27], ⟨289, true, (207159/500000)⟩⟩, ⟨.polynomial 67, [46, 21, 77], ⟨138, true, (373217/1000000)⟩⟩, ⟨.polynomial 69, [19, 22, 75], ⟨378, true, (324603/1000000)⟩⟩, ⟨.polynomial 70, [23, 86, 30], ⟨389, true, (182893/500000)⟩⟩]
def state75 : List Endpoint := [⟨389, true, (182893/500000)⟩, ⟨378, true, (324603/1000000)⟩, ⟨138, true, (373217/1000000)⟩, ⟨289, true, (207159/500000)⟩, ⟨128, true, (17061/40000)⟩, ⟨249, true, (224859/500000)⟩, ⟨146, false, (2791/5000)⟩, ⟨18, true, (366633/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 71, [83, 20, 81], ⟨156, true, (339391/1000000)⟩⟩, ⟨.polynomial 72, [84, 20, 80], ⟨158, true, (207111/500000)⟩⟩, ⟨.polynomial 73, [83, 80, 24], ⟨169, true, (58683/200000)⟩⟩, ⟨.polynomial 4, [106, 98, 45, 47, 77], ⟨28, true, (141037/1000000)⟩⟩, ⟨.polynomial 74, [107, 6, 65, 98, 79], ⟨123, true, (127113/1000000)⟩⟩, ⟨.polynomial 75, [108, 5, 13, 99, 80], ⟨239, true, (157373/1000000)⟩⟩, ⟨.polynomial 9, [1, 94, 100, 95, 70], ⟨234, true, (57641/500000)⟩⟩, ⟨.polynomial 76, [0, 44, 99, 96, 79], ⟨346, true, (29913/250000)⟩⟩]
def state76 : List Endpoint := [⟨346, true, (29913/250000)⟩, ⟨234, true, (57641/500000)⟩, ⟨239, true, (157373/1000000)⟩, ⟨123, true, (127113/1000000)⟩, ⟨28, true, (141037/1000000)⟩, ⟨169, true, (58683/200000)⟩, ⟨158, true, (207111/500000)⟩, ⟨156, true, (339391/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 10, [1, 44, 101, 96, 41], ⟨248, true, (31667/250000)⟩⟩, ⟨.polynomial 102, [49, 43, 102, 94, 80], ⟨145, true, (6283/50000)⟩⟩, ⟨.polynomial 77, [96, 44, 95, 46, 70], ⟨489, true, (162357/1000000)⟩⟩, ⟨.polynomial 78, [97, 93, 96, 9, 71], ⟨589, true, (30831/200000)⟩⟩, ⟨.polynomial 79, [105, 93, 27, 96, 18], ⟨127, true, (30599/200000)⟩⟩, ⟨.polynomial 80, [102, 94, 62, 97, 19], ⟨137, true, (70557/500000)⟩⟩, ⟨.polynomial 15, [106, 13, 105, 51, 43], ⟨456, true, (36897/250000)⟩⟩, ⟨.polynomial 93, [96, 8, 36, 108, 1, 107, 33], ⟨136, true, (153093/1000000)⟩⟩]
def state77 : List Endpoint := [⟨136, true, (153093/1000000)⟩, ⟨456, true, (36897/250000)⟩, ⟨137, true, (70557/500000)⟩, ⟨127, true, (30599/200000)⟩, ⟨589, true, (30831/200000)⟩, ⟨489, true, (162357/1000000)⟩, ⟨145, true, (6283/50000)⟩, ⟨248, true, (31667/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 24, [15, 7, 96, 56, 14, 108, 88], ⟨568, true, (3213/25000)⟩⟩, ⟨.polynomial 94, [102, 31, 71, 109, 58, 108, 45], ⟨45, true, (4069/20000)⟩⟩, ⟨.polynomial 82, [54, 48, 20, 110, 106, 33, 51], ⟨268, true, (27339/250000)⟩⟩, ⟨.polynomial 26, [56, 109, 100, 24, 103, 54, 87], ⟨467, true, (40739/250000)⟩⟩, ⟨.polynomial 27, [104, 23, 99, 25, 56, 110, 88], ⟨478, true, (215157/1000000)⟩⟩, ⟨.polynomial 83, [3, 7, 53, 82, 120, 110, 86], ⟨47, true, (154627/1000000)⟩⟩, ⟨.polynomial 29, [18, 109, 117, 52, 64, 46, 89], ⟨36, true, (14893/100000)⟩⟩, ⟨.polynomial 99, [33, 57, 113, 112, 17, 107, 95], ⟨379, true, (27083/250000)⟩⟩]
def state78 : List Endpoint := [⟨379, true, (27083/250000)⟩, ⟨36, true, (14893/100000)⟩, ⟨47, true, (154627/1000000)⟩, ⟨478, true, (215157/1000000)⟩, ⟨467, true, (40739/250000)⟩, ⟨268, true, (27339/250000)⟩, ⟨45, true, (4069/20000)⟩, ⟨568, true, (3213/25000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨379, true, (27083/250000)⟩, ⟨36, true, (14893/100000)⟩, ⟨47, true, (154627/1000000)⟩, ⟨478, true, (215157/1000000)⟩, ⟨467, true, (40739/250000)⟩, ⟨268, true, (27339/250000)⟩, ⟨45, true, (4069/20000)⟩, ⟨568, true, (3213/25000)⟩, ⟨136, true, (153093/1000000)⟩, ⟨456, true, (36897/250000)⟩, ⟨137, true, (70557/500000)⟩, ⟨127, true, (30599/200000)⟩, ⟨589, true, (30831/200000)⟩, ⟨489, true, (162357/1000000)⟩, ⟨145, true, (6283/50000)⟩, ⟨346, true, (29913/250000)⟩, ⟨234, true, (57641/500000)⟩, ⟨239, true, (157373/1000000)⟩, ⟨123, true, (127113/1000000)⟩, ⟨28, true, (141037/1000000)⟩, ⟨169, true, (58683/200000)⟩, ⟨158, true, (207111/500000)⟩, ⟨156, true, (339391/1000000)⟩, ⟨378, true, (324603/1000000)⟩, ⟨128, true, (17061/40000)⟩, ⟨146, false, (2791/5000)⟩, ⟨18, true, (366633/1000000)⟩, ⟨24, true, (343667/1000000)⟩, ⟨237, true, (4703/40000)⟩, ⟨267, true, (132479/1000000)⟩, ⟨469, true, (3081/15625)⟩, ⟨126, true, (112151/500000)⟩, ⟨247, false, (628919/1000000)⟩, ⟨567, true, (153391/1000000)⟩, ⟨367, true, (52189/500000)⟩, ⟨69, true, (358499/1000000)⟩, ⟨269, false, (98387/250000)⟩, ⟨689, true, (145561/1000000)⟩, ⟨269, true, (79767/500000)⟩, ⟨245, true, (333413/1000000)⟩, ⟨29, true, (10707/31250)⟩, ⟨59, true, (76413/250000)⟩, ⟨579, true, (29913/250000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨258, false, (773216117123/1000000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 30, 31, 33, 34, 36, 37, 39, 42, 44, 45, 47, 52, 55, 59, 64, 66, 78, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 35, [73, 26, 79, 24, 40, 62, 46], ⟨27, true, (31349/200000)⟩⟩, ⟨.polynomial 36, [85, 65, 84, 35, 46, 34, 50], ⟨67, true, (27867/200000)⟩⟩, ⟨.polynomial 100, [87, 39, 79, 37, 21, 72, 38], ⟨38, true, (152443/1000000)⟩⟩, ⟨.polynomial 39, [42, 64, 17, 76, 79, 45, 56], ⟨479, true, (4693/31250)⟩⟩, ⟨.polynomial 40, [3, 83, 77], ⟨29, true, (68549/200000)⟩⟩, ⟨.polynomial 101, [7, 86, 72], ⟨14, true, (340627/1000000)⟩⟩, ⟨.polynomial 84, [8, 85, 2], ⟨49, true, (397803/1000000)⟩⟩, ⟨.polynomial 43, [82, 81, 16], ⟨245, true, (83397/250000)⟩⟩]
def state79 : List Endpoint := [⟨245, true, (83397/250000)⟩, ⟨49, true, (397803/1000000)⟩, ⟨14, true, (340627/1000000)⟩, ⟨29, true, (68549/200000)⟩, ⟨479, true, (4693/31250)⟩, ⟨38, true, (152443/1000000)⟩, ⟨67, true, (27867/200000)⟩, ⟨27, true, (31349/200000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 45, [82, 13, 15], ⟨258, true, (82719/250000)⟩⟩, ⟨.polynomial 46, [20, 82, 70], ⟨129, true, (67799/200000)⟩⟩, ⟨.polynomial 96, [39, 15, 70], ⟨278, true, (66967/200000)⟩⟩, ⟨.polynomial 47, [16, 49, 48], ⟨289, true, (414451/1000000)⟩⟩, ⟨.polynomial 98, [27, 46, 16], ⟨347, true, (193493/500000)⟩⟩, ⟨.polynomial 86, [28, 83, 43], ⟨349, true, (102459/250000)⟩⟩, ⟨.polynomial 49, [81, 18, 78], ⟨146, true, (87239/250000)⟩⟩, ⟨.polynomial 50, [82, 18, 77], ⟨148, true, (401157/1000000)⟩⟩]
def state80 : List Endpoint := [⟨148, true, (401157/1000000)⟩, ⟨146, true, (87239/250000)⟩, ⟨349, true, (102459/250000)⟩, ⟨347, true, (193493/500000)⟩, ⟨289, true, (414451/1000000)⟩, ⟨278, true, (66967/200000)⟩, ⟨129, true, (67799/200000)⟩, ⟨258, true, (82719/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 87, [51, 75], ⟨269, true, (3989/25000)⟩⟩, ⟨.polynomial 89, [37, 42], ⟨149, true, (133313/1000000)⟩⟩, ⟨.polynomial 57, [32], ⟨134, false, (43717/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [78, 92, 98, 18, 38, 75], ⟨78, false, (279677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [79, 93, 99, 19, 26, 12, 88], ⟨457, true, (37627/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [80, 94, 100, 20, 99, 9], ⟨789, true, (18159/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [2, 82, 102, 20, 63, 64, 34], ⟨569, true, (159171/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [3, 83, 103, 21, 101, 1], ⟨689, true, (72789/500000)⟩⟩]
def state81 : List Endpoint := [⟨689, true, (72789/500000)⟩, ⟨569, true, (159171/1000000)⟩, ⟨789, true, (18159/100000)⟩, ⟨457, true, (37627/250000)⟩, ⟨78, false, (279677/500000)⟩, ⟨134, false, (43717/50000)⟩, ⟨149, true, (133313/1000000)⟩, ⟨269, true, (3989/25000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [80, 0, 59, 104, 109, 101, 41], ⟨236, true, (9991/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [80, 10, 56, 100, 79, 15], ⟨269, false, (196709/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [81, 11, 57, 101, 42, 98], ⟨346, true, (29917/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [82, 12, 58, 102, 80, 71], ⟨156, false, (612197/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [60, 32, 57, 103, 105, 99, 51], ⟨368, true, (127247/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [81, 36, 34, 103, 24, 70, 107], ⟨69, true, (179263/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [81, 91, 103, 41, 5, 38, 100], ⟨367, true, (26099/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [82, 92, 104, 42, 105, 53, 8], ⟨567, true, (76711/500000)⟩⟩]
def state82 : List Endpoint := [⟨567, true, (76711/500000)⟩, ⟨367, true, (26099/250000)⟩, ⟨69, true, (179263/500000)⟩, ⟨368, true, (127247/1000000)⟩, ⟨156, false, (612197/1000000)⟩, ⟨346, true, (29917/250000)⟩, ⟨269, false, (196709/500000)⟩, ⟨236, true, (9991/100000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨567, true, (76711/500000)⟩, ⟨367, true, (26099/250000)⟩, ⟨69, true, (179263/500000)⟩, ⟨368, true, (127247/1000000)⟩, ⟨156, false, (612197/1000000)⟩, ⟨346, true, (29917/250000)⟩, ⟨269, false, (196709/500000)⟩, ⟨236, true, (9991/100000)⟩, ⟨689, true, (72789/500000)⟩, ⟨457, true, (37627/250000)⟩, ⟨134, false, (43717/50000)⟩, ⟨149, true, (133313/1000000)⟩, ⟨269, true, (3989/25000)⟩, ⟨148, true, (401157/1000000)⟩, ⟨146, true, (87239/250000)⟩, ⟨349, true, (102459/250000)⟩, ⟨347, true, (193493/500000)⟩, ⟨278, true, (66967/200000)⟩, ⟨258, true, (82719/250000)⟩, ⟨245, true, (83397/250000)⟩, ⟨49, true, (397803/1000000)⟩, ⟨14, true, (340627/1000000)⟩, ⟨29, true, (68549/200000)⟩, ⟨479, true, (4693/31250)⟩, ⟨38, true, (152443/1000000)⟩, ⟨379, true, (27083/250000)⟩, ⟨36, true, (14893/100000)⟩, ⟨467, true, (40739/250000)⟩, ⟨268, true, (27339/250000)⟩, ⟨136, true, (153093/1000000)⟩, ⟨137, true, (70557/500000)⟩, ⟨127, true, (30599/200000)⟩, ⟨589, true, (30831/200000)⟩, ⟨489, true, (162357/1000000)⟩, ⟨234, true, (57641/500000)⟩, ⟨123, true, (127113/1000000)⟩, ⟨158, true, (207111/500000)⟩, ⟨24, true, (343667/1000000)⟩, ⟨237, true, (4703/40000)⟩, ⟨469, true, (3081/15625)⟩, ⟨59, true, (76413/250000)⟩, ⟨579, true, (29913/250000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨389, false, (824478957/1250000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨349, false, (4111294857/5000000000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨39, false, (51717225917/62500000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 32, 33, 36, 37, 40, 42, 43, 44, 45, 48, 50, 53, 59, 60, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [50, 59, 71, 31, 18, 36, 32], ⟨578, true, (114223/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [11, 66, 31, 17, 35, 54], ⟨247, false, (125763/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [12, 67, 32, 18, 12], ⟨347, false, (320113/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [0, 30, 4, 8, 47, 24, 82], ⟨16, true, (2259/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [1, 31, 5, 9, 39, 78, 35], ⟨126, true, (224387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [54, 44, 73, 10, 88, 42, 27], ⟨26, true, (78849/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [48, 64, 9, 7, 21, 29, 39], ⟨469, true, (4933/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [53, 15, 75, 10, 45, 24, 78], ⟨267, true, (66261/500000)⟩⟩]
def state83 : List Endpoint := [⟨267, true, (66261/500000)⟩, ⟨469, true, (4933/25000)⟩, ⟨26, true, (78849/500000)⟩, ⟨126, true, (224387/1000000)⟩, ⟨16, true, (2259/12500)⟩, ⟨347, false, (320113/500000)⟩, ⟨247, false, (125763/200000)⟩, ⟨578, true, (114223/500000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 70, 8, 72, 90, 52, 34], ⟨37, true, (240463/1000000)⟩⟩, ⟨.polynomial 62, [0, 86, 34], ⟨39, true, (88359/200000)⟩⟩, ⟨.polynomial 64, [6, 88, 71], ⟨18, true, (1146/3125)⟩⟩, ⟨.polynomial 0, [64, 84, 6], ⟨146, false, (111623/200000)⟩⟩, ⟨.polynomial 91, [85, 24, 5], ⟨249, true, (11247/25000)⟩⟩, ⟨.polynomial 66, [8, 41, 74], ⟨128, true, (426743/1000000)⟩⟩, ⟨.polynomial 92, [42, 26, 22], ⟨289, true, (207247/500000)⟩⟩, ⟨.polynomial 67, [44, 18, 76], ⟨138, true, (18667/50000)⟩⟩]
def state84 : List Endpoint := [⟨138, true, (18667/50000)⟩, ⟨289, true, (207247/500000)⟩, ⟨128, true, (426743/1000000)⟩, ⟨249, true, (11247/25000)⟩, ⟨146, false, (111623/200000)⟩, ⟨18, true, (1146/3125)⟩, ⟨39, true, (88359/200000)⟩, ⟨37, true, (240463/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 69, [17, 19, 74], ⟨378, true, (324643/1000000)⟩⟩, ⟨.polynomial 70, [20, 85, 25], ⟨389, true, (14633/40000)⟩⟩, ⟨.polynomial 71, [82, 18, 80], ⟨156, true, (169711/500000)⟩⟩, ⟨.polynomial 72, [83, 18, 79], ⟨158, true, (207223/500000)⟩⟩, ⟨.polynomial 4, [103, 96, 42, 44, 75], ⟨28, true, (141141/1000000)⟩⟩, ⟨.polynomial 74, [104, 5, 65, 96, 77], ⟨123, true, (127137/1000000)⟩⟩, ⟨.polynomial 75, [105, 4, 12, 97, 78], ⟨239, true, (787/5000)⟩⟩, ⟨.polynomial 9, [1, 92, 98, 93, 70], ⟨234, true, (23057/200000)⟩⟩]
def state85 : List Endpoint := [⟨234, true, (23057/200000)⟩, ⟨239, true, (787/5000)⟩, ⟨123, true, (127137/1000000)⟩, ⟨28, true, (141141/1000000)⟩, ⟨158, true, (207223/500000)⟩, ⟨156, true, (169711/500000)⟩, ⟨389, true, (14633/40000)⟩, ⟨378, true, (324643/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨234, true, (23057/200000)⟩, ⟨239, true, (787/5000)⟩, ⟨123, true, (127137/1000000)⟩, ⟨28, true, (141141/1000000)⟩, ⟨158, true, (207223/500000)⟩, ⟨156, true, (169711/500000)⟩, ⟨378, true, (324643/1000000)⟩, ⟨138, true, (18667/50000)⟩, ⟨289, true, (207247/500000)⟩, ⟨128, true, (426743/1000000)⟩, ⟨249, true, (11247/25000)⟩, ⟨146, false, (111623/200000)⟩, ⟨18, true, (1146/3125)⟩, ⟨267, true, (66261/500000)⟩, ⟨469, true, (4933/25000)⟩, ⟨26, true, (78849/500000)⟩, ⟨126, true, (224387/1000000)⟩, ⟨247, false, (125763/200000)⟩, ⟨567, true, (76711/500000)⟩, ⟨367, true, (26099/250000)⟩, ⟨69, true, (179263/500000)⟩, ⟨269, false, (196709/500000)⟩, ⟨236, true, (9991/100000)⟩, ⟨689, true, (72789/500000)⟩, ⟨457, true, (37627/250000)⟩, ⟨134, false, (43717/50000)⟩, ⟨149, true, (133313/1000000)⟩, ⟨269, true, (3989/25000)⟩, ⟨148, true, (401157/1000000)⟩, ⟨146, true, (87239/250000)⟩, ⟨245, true, (83397/250000)⟩, ⟨49, true, (397803/1000000)⟩, ⟨29, true, (68549/200000)⟩, ⟨136, true, (153093/1000000)⟩, ⟨59, true, (76413/250000)⟩, ⟨579, true, (29913/250000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨125, false, (418615934017/500000000000)⟩, ⟨249, false, (433592184473/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 22, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 43, 44, 46, 53, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 76, [0, 29, 63, 60, 45], ⟨346, true, (11967/100000)⟩⟩, ⟨.polynomial 102, [31, 27, 65, 57, 45], ⟨145, true, (125709/1000000)⟩⟩, ⟨.polynomial 77, [59, 28, 58, 30, 39], ⟨489, true, (40609/250000)⟩⟩, ⟨.polynomial 78, [60, 57, 59, 7, 40], ⟨589, true, (154223/1000000)⟩⟩, ⟨.polynomial 79, [68, 57, 20, 59, 15], ⟨127, true, (19129/125000)⟩⟩, ⟨.polynomial 80, [65, 58, 38, 60, 16], ⟨137, true, (141153/1000000)⟩⟩, ⟨.polynomial 93, [59, 6, 25, 70, 0, 69, 23], ⟨136, true, (19143/125000)⟩⟩, ⟨.polynomial 94, [63, 22, 41, 70, 38, 69, 28], ⟨45, true, (203567/1000000)⟩⟩]
def state86 : List Endpoint := [⟨45, true, (203567/1000000)⟩, ⟨136, true, (19143/125000)⟩, ⟨137, true, (141153/1000000)⟩, ⟨127, true, (19129/125000)⟩, ⟨589, true, (154223/1000000)⟩, ⟨489, true, (40609/250000)⟩, ⟨145, true, (125709/1000000)⟩, ⟨346, true, (11967/100000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 82, [36, 30, 15, 71, 67, 24, 33], ⟨268, true, (109417/1000000)⟩⟩, ⟨.polynomial 26, [38, 70, 62, 19, 64, 36, 51], ⟨467, true, (163009/1000000)⟩⟩, ⟨.polynomial 27, [65, 18, 61, 20, 38, 71, 52], ⟨478, true, (215249/1000000)⟩⟩, ⟨.polynomial 83, [3, 5, 35, 49, 81, 71, 52], ⟨47, true, (154679/1000000)⟩⟩, ⟨.polynomial 35, [73, 24, 79, 21, 44, 63, 51], ⟨27, true, (156803/1000000)⟩⟩, ⟨.polynomial 36, [85, 66, 84, 32, 51, 31, 54], ⟨67, true, (139351/1000000)⟩⟩, ⟨.polynomial 39, [44, 64, 12, 75, 78, 49, 57], ⟨479, true, (150201/1000000)⟩⟩, ⟨.polynomial 40, [2, 82, 76], ⟨29, true, (342803/1000000)⟩⟩]
def state87 : List Endpoint := [⟨29, true, (342803/1000000)⟩, ⟨479, true, (150201/1000000)⟩, ⟨67, true, (139351/1000000)⟩, ⟨27, true, (156803/1000000)⟩, ⟨47, true, (154679/1000000)⟩, ⟨478, true, (215249/1000000)⟩, ⟨467, true, (163009/1000000)⟩, ⟨268, true, (109417/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 101, [4, 85, 71], ⟨14, true, (340679/1000000)⟩⟩, ⟨.polynomial 47, [8, 44, 40], ⟨289, true, (82911/200000)⟩⟩, ⟨.polynomial 98, [17, 37, 8], ⟨347, true, (15483/40000)⟩⟩, ⟨.polynomial 86, [18, 77, 33], ⟨349, true, (40999/100000)⟩⟩, ⟨.polynomial 49, [75, 10, 73], ⟨146, true, (349009/1000000)⟩⟩, ⟨.polynomial 50, [76, 10, 72], ⟨148, true, (401249/1000000)⟩⟩, ⟨.polynomial 87, [42, 70], ⟨269, true, (39893/250000)⟩⟩, ⟨.polynomial 57, [21], ⟨134, false, (874291/1000000)⟩⟩]
def state88 : List Endpoint := [⟨134, false, (874291/1000000)⟩, ⟨269, true, (39893/250000)⟩, ⟨148, true, (401249/1000000)⟩, ⟨146, true, (349009/1000000)⟩, ⟨349, true, (40999/100000)⟩, ⟨347, true, (15483/40000)⟩, ⟨289, true, (82911/200000)⟩, ⟨14, true, (340679/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨134, false, (874291/1000000)⟩, ⟨269, true, (39893/250000)⟩, ⟨148, true, (401249/1000000)⟩, ⟨146, true, (349009/1000000)⟩, ⟨349, true, (40999/100000)⟩, ⟨347, true, (15483/40000)⟩, ⟨289, true, (82911/200000)⟩, ⟨14, true, (340679/1000000)⟩, ⟨29, true, (342803/1000000)⟩, ⟨479, true, (150201/1000000)⟩, ⟨67, true, (139351/1000000)⟩, ⟨27, true, (156803/1000000)⟩, ⟨467, true, (163009/1000000)⟩, ⟨268, true, (109417/1000000)⟩, ⟨136, true, (19143/125000)⟩, ⟨137, true, (141153/1000000)⟩, ⟨127, true, (19129/125000)⟩, ⟨589, true, (154223/1000000)⟩, ⟨489, true, (40609/250000)⟩, ⟨234, true, (23057/200000)⟩, ⟨239, true, (787/5000)⟩, ⟨123, true, (127137/1000000)⟩, ⟨28, true, (141141/1000000)⟩, ⟨156, true, (169711/500000)⟩, ⟨378, true, (324643/1000000)⟩, ⟨267, true, (66261/500000)⟩, ⟨126, true, (224387/1000000)⟩, ⟨247, false, (125763/200000)⟩, ⟨69, true, (179263/500000)⟩, ⟨59, true, (76413/250000)⟩, ⟨579, true, (29913/250000)⟩, ⟨378, false, (539197/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨89, false, (866299/1000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨29, false, (283842336379/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 29, 30, 37, 40, 41, 44, 58, 59, 60, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [40, 51, 57, 11, 22, 38], ⟨78, false, (559337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [41, 52, 58, 12, 57, 7], ⟨789, true, (181607/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [1, 43, 60, 12, 31, 32, 19], ⟨569, true, (15919/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [2, 44, 61, 13, 59, 1], ⟨689, true, (29117/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [42, 0, 32, 62, 66, 59, 24], ⟨236, true, (99913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [42, 8, 31, 58, 24, 55], ⟨346, true, (119677/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [33, 18, 31, 59, 61, 55, 30], ⟨368, true, (127259/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [43, 49, 58, 23, 2, 21, 55], ⟨367, true, (20881/200000)⟩⟩]
def state89 : List Endpoint := [⟨367, true, (20881/200000)⟩, ⟨368, true, (127259/1000000)⟩, ⟨346, true, (119677/1000000)⟩, ⟨236, true, (99913/1000000)⟩, ⟨689, true, (29117/200000)⟩, ⟨569, true, (15919/100000)⟩, ⟨789, true, (181607/1000000)⟩, ⟨78, false, (559337/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [44, 50, 59, 24, 60, 31, 5], ⟨567, true, (76719/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [9, 56, 24, 14, 9], ⟨347, false, (320069/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [0, 22, 2, 4, 42, 17, 69], ⟨16, true, (4519/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [1, 23, 3, 5, 32, 65, 27], ⟨126, true, (14027/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [43, 53, 5, 4, 16, 21, 30], ⟨469, true, (98689/500000)⟩⟩, ⟨.polynomial 64, [2, 71, 57], ⟨18, true, (9169/25000)⟩⟩, ⟨.polynomial 0, [51, 67, 2], ⟨146, false, (55807/100000)⟩⟩, ⟨.polynomial 91, [68, 16, 2], ⟨249, true, (8999/20000)⟩⟩]
def state90 : List Endpoint := [⟨249, true, (8999/20000)⟩, ⟨146, false, (55807/100000)⟩, ⟨18, true, (9169/25000)⟩, ⟨469, true, (98689/500000)⟩, ⟨126, true, (14027/62500)⟩, ⟨16, true, (4519/25000)⟩, ⟨347, false, (320069/500000)⟩, ⟨567, true, (76719/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨249, true, (8999/20000)⟩, ⟨146, false, (55807/100000)⟩, ⟨18, true, (9169/25000)⟩, ⟨126, true, (14027/62500)⟩, ⟨567, true, (76719/500000)⟩, ⟨367, true, (20881/200000)⟩, ⟨368, true, (127259/1000000)⟩, ⟨689, true, (29117/200000)⟩, ⟨269, true, (39893/250000)⟩, ⟨148, true, (401249/1000000)⟩, ⟨146, true, (349009/1000000)⟩, ⟨29, true, (342803/1000000)⟩, ⟨268, true, (109417/1000000)⟩, ⟨136, true, (19143/125000)⟩, ⟨59, true, (76413/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (168470607813/250000000000)⟩, ⟨138, false, (662403121411/1000000000000)⟩, ⟨135, false, (437251/500000)⟩, ⟨129, false, (273391041021/500000000000)⟩, ⟨124, false, (437750625963/500000000000)⟩, ⟨38, false, (119295220139/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (536899/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 4, 7, 8, 9, 12, 17, 18, 19, 24, 29, 30, 45, 48, 49, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 66, [3, 12, 25], ⟨128, true, (426849/1000000)⟩⟩, ⟨.polynomial 92, [13, 9, 8], ⟨289, true, (207287/500000)⟩⟩, ⟨.polynomial 67, [15, 8, 27], ⟨138, true, (373403/1000000)⟩⟩, ⟨.polynomial 74, [43, 0, 18, 37, 24], ⟨123, true, (127149/1000000)⟩⟩, ⟨.polynomial 9, [0, 33, 38, 34, 21], ⟨234, true, (115287/1000000)⟩⟩, ⟨.polynomial 79, [38, 31, 8, 33, 6], ⟨127, true, (38263/250000)⟩⟩, ⟨.polynomial 26, [16, 37, 32, 6, 34, 14, 25], ⟨467, true, (20379/125000)⟩⟩, ⟨.polynomial 27, [35, 5, 31, 7, 16, 38, 26], ⟨478, true, (21529/100000)⟩⟩]
def state91 : List Endpoint := [⟨478, true, (21529/100000)⟩, ⟨467, true, (20379/125000)⟩, ⟨127, true, (38263/250000)⟩, ⟨234, true, (115287/1000000)⟩, ⟨123, true, (127149/1000000)⟩, ⟨138, true, (373403/1000000)⟩, ⟨289, true, (207287/500000)⟩, ⟨128, true, (426849/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 35, [39, 10, 44, 7, 19, 32, 24], ⟨27, true, (156831/1000000)⟩⟩, ⟨.polynomial 36, [48, 35, 47, 14, 24, 13, 27], ⟨67, true, (139359/1000000)⟩⟩, ⟨.polynomial 40, [1, 46, 41], ⟨29, true, (342831/1000000)⟩⟩, ⟨.polynomial 85, [1, 48, 33], ⟨78, true, (325359/1000000)⟩⟩, ⟨.polynomial 46, [6, 43, 35], ⟨129, true, (84763/250000)⟩⟩, ⟨.polynomial 49, [41, 6, 39], ⟨146, true, (43629/125000)⟩⟩, ⟨.polynomial 50, [42, 6, 38], ⟨148, true, (40129/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [35, 1, 18, 47, 10, 45], ⟨346, true, (374/3125)⟩⟩]
def state92 : List Endpoint := [⟨346, true, (374/3125)⟩, ⟨148, true, (40129/100000)⟩, ⟨146, true, (43629/125000)⟩, ⟨129, true, (84763/250000)⟩, ⟨78, true, (325359/1000000)⟩, ⟨29, true, (342831/1000000)⟩, ⟨67, true, (139359/1000000)⟩, ⟨27, true, (156831/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-342831/1000000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-76413/250000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-84763/250000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-40129/100000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-374/3125),[])]
def factor10 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-43629/125000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-325359/1000000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
def factor25 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (342831/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((342831/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (76413/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((76413/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨129, true, (84763/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((84763/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨148, true, (40129/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((40129/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨346, true, (374/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((374/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (43629/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((43629/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (325359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((325359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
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
  · have he := p.projected_budgets.2.t6
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((135347/1000000),(466253/1000000)), ((23371/125000),(574159/1000000)), ((540607/1000000),(34961/40000)), ((540607/1000000),(218391/250000)), ((540607/1000000),(34961/40000)), ((540607/1000000),(218391/250000)), ((449301/1000000),(50799/62500)), ((228261/1000000),(131211/250000)), ((159579/1000000),(456649/1000000)), ((230289/500000),(390373/500000)), ((802493/1000000),1), ((67671/500000),(236327/500000)), ((69239/500000),(520681/1000000)), ((207299/250000),1)]

def box0 : Box := [((133701/1000000),(46863/100000)), ((92067/500000),(71827/125000)), ((536899/1000000),(874289/1000000)), ((268629/500000),(437251/500000)), ((536899/1000000),(437251/500000)), ((536899/1000000),(875719/1000000)), ((224551/500000),(817123/1000000)), ((226163/1000000),(529441/1000000)), ((247/1600),(228997/500000)), ((91403/200000),(12228/15625)), ((801109/1000000),1), ((13471/100000),(59801/125000)), ((67933/500000),(521677/1000000)), ((827701/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(92067/500000)⟩, ⟨1,10,true,(801109/1000000)⟩, ⟨1,13,true,(827701/1000000)⟩, ⟨2,12,false,(521677/1000000)⟩, ⟨3,11,true,(13471/100000)⟩, ⟨4,12,true,(67933/500000)⟩, ⟨5,2,false,(874289/1000000)⟩, ⟨6,3,true,(268629/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((133701/1000000),(46863/100000)), ((92067/500000),(71827/125000)), ((536899/1000000),(874289/1000000)), ((268629/500000),(437251/500000)), ((536899/1000000),(437251/500000)), ((536899/1000000),(874093/1000000)), ((224551/500000),(406771/500000)), ((113577/500000),(262697/500000)), ((7903/50000),(457423/1000000)), ((91403/200000),(781281/1000000)), ((801109/1000000),1), ((13471/100000),(94691/200000)), ((67933/500000),(521677/1000000)), ((827701/1000000),1)]
def cutGroup1 : List Cut := [⟨7,11,false,(94691/200000)⟩, ⟨8,5,false,(874093/1000000)⟩, ⟨9,6,false,(406771/500000)⟩, ⟨10,7,false,(262697/500000)⟩, ⟨11,9,false,(781281/1000000)⟩, ⟨12,7,true,(113577/500000)⟩, ⟨13,8,true,(7903/50000)⟩, ⟨14,8,false,(457423/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((4211/31250),(46863/100000)), ((92067/500000),(71827/125000)), ((536899/1000000),(874213/1000000)), ((268629/500000),(874093/1000000)), ((536899/1000000),(874213/1000000)), ((268629/500000),(874093/1000000)), ((224551/500000),(406771/500000)), ((113577/500000),(262697/500000)), ((7903/50000),(457423/1000000)), ((459219/1000000),(781281/1000000)), ((801109/1000000),1), ((4211/31250),(94691/200000)), ((67933/500000),(521677/1000000)), ((827701/1000000),1)]
def cutGroup2 : List Cut := [⟨15,9,true,(459219/1000000)⟩, ⟨16,3,false,(874093/1000000)⟩, ⟨16,5,true,(268629/500000)⟩, ⟨17,4,false,(874289/1000000)⟩, ⟨18,0,true,(4211/31250)⟩, ⟨19,11,true,(4211/31250)⟩, ⟨20,2,false,(874213/1000000)⟩, ⟨21,4,false,(874213/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((4211/31250),(23341/50000)), ((92067/500000),(71799/125000)), ((33669/62500),(874213/1000000)), ((268629/500000),(874043/1000000)), ((33669/62500),(874213/1000000)), ((268629/500000),(874043/1000000)), ((22459/50000),(406771/500000)), ((113577/500000),(262697/500000)), ((7903/50000),(457423/1000000)), ((459219/1000000),(781281/1000000)), ((801109/1000000),1), ((4211/31250),(94691/200000)), ((67933/500000),(521677/1000000)), ((827701/1000000),1)]
def cutGroup3 : List Cut := [⟨22,3,false,(874043/1000000)⟩, ⟨23,5,false,(874043/1000000)⟩, ⟨24,4,true,(268629/500000)⟩, ⟨25,1,false,(71799/125000)⟩, ⟨26,0,false,(23341/50000)⟩, ⟨26,4,true,(33669/62500)⟩, ⟨27,6,true,(22459/50000)⟩, ⟨28,2,true,(33669/62500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134767/1000000),(23341/50000)), ((46561/250000),(71799/125000)), ((33669/62500),(874131/1000000)), ((268629/500000),(874043/1000000)), ((33669/62500),(874213/1000000)), ((268629/500000),(874043/1000000)), ((22459/50000),(406771/500000)), ((113577/500000),(262697/500000)), ((7903/50000),(457423/1000000)), ((459219/1000000),(781281/1000000)), ((802087/1000000),1), ((6759/50000),(94691/200000)), ((4261/31250),(260477/500000)), ((828759/1000000),1)]
def cutGroup4 : List Cut := [⟨29,0,true,(134767/1000000)⟩, ⟨0,1,true,(46561/250000)⟩, ⟨1,10,true,(802087/1000000)⟩, ⟨1,13,true,(828759/1000000)⟩, ⟨2,12,false,(260477/500000)⟩, ⟨3,11,true,(6759/50000)⟩, ⟨4,12,true,(4261/31250)⟩, ⟨5,2,false,(874131/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((134767/1000000),(23341/50000)), ((46561/250000),(71799/125000)), ((33669/62500),(874131/1000000)), ((539827/1000000),(874043/1000000)), ((33669/62500),(874213/1000000)), ((268629/500000),(873961/1000000)), ((22459/50000),(162573/200000)), ((14247/62500),(131249/250000)), ((31723/200000),(457423/1000000)), ((459219/1000000),(780999/1000000)), ((802087/1000000),1), ((6759/50000),(472753/1000000)), ((4261/31250),(260477/500000)), ((828759/1000000),1)]
def cutGroup5 : List Cut := [⟨6,3,true,(539827/1000000)⟩, ⟨7,11,false,(472753/1000000)⟩, ⟨8,5,false,(873961/1000000)⟩, ⟨9,6,false,(162573/200000)⟩, ⟨10,7,false,(131249/250000)⟩, ⟨11,9,false,(780999/1000000)⟩, ⟨12,7,true,(14247/62500)⟩, ⟨13,8,true,(31723/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((33799/250000),(23341/50000)), ((46561/250000),(71799/125000)), ((33669/62500),(174823/200000)), ((539827/1000000),(873961/1000000)), ((33669/62500),(874131/1000000)), ((539827/1000000),(873961/1000000)), ((22459/50000),(162573/200000)), ((14247/62500),(131249/250000)), ((31723/200000),(456853/1000000)), ((460191/1000000),(780999/1000000)), ((802087/1000000),1), ((33799/250000),(472753/1000000)), ((4261/31250),(260477/500000)), ((828759/1000000),1)]
def cutGroup6 : List Cut := [⟨14,8,false,(456853/1000000)⟩, ⟨15,9,true,(460191/1000000)⟩, ⟨16,3,false,(873961/1000000)⟩, ⟨16,5,true,(539827/1000000)⟩, ⟨17,4,false,(874131/1000000)⟩, ⟨18,0,true,(33799/250000)⟩, ⟨19,11,true,(33799/250000)⟩, ⟨20,2,false,(174823/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((33799/250000),(18667/40000)), ((46561/250000),(71793/125000)), ((539827/1000000),(174823/200000)), ((539827/1000000),(109243/125000)), ((539827/1000000),(174823/200000)), ((539827/1000000),(109243/125000)), ((449263/1000000),(162573/200000)), ((14247/62500),(131249/250000)), ((31723/200000),(456853/1000000)), ((460191/1000000),(780999/1000000)), ((802087/1000000),1), ((33799/250000),(472753/1000000)), ((4261/31250),(260477/500000)), ((828759/1000000),1)]
def cutGroup7 : List Cut := [⟨21,4,false,(174823/200000)⟩, ⟨22,3,false,(109243/125000)⟩, ⟨23,5,false,(109243/125000)⟩, ⟨24,4,true,(539827/1000000)⟩, ⟨25,1,false,(71793/125000)⟩, ⟨26,0,false,(18667/40000)⟩, ⟨27,6,true,(449263/1000000)⟩, ⟨28,2,true,(539827/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((33799/250000),(18667/40000)), ((23371/125000),(71793/125000)), ((539827/1000000),(874087/1000000)), ((540607/1000000),(109243/125000)), ((539827/1000000),(174823/200000)), ((539827/1000000),(109243/125000)), ((449263/1000000),(162573/200000)), ((14247/62500),(131249/250000)), ((31723/200000),(456853/1000000)), ((460191/1000000),(780999/1000000)), ((802493/1000000),1), ((67671/500000),(472753/1000000)), ((69239/500000),(520681/1000000)), ((207299/250000),1)]
def cutGroup8 : List Cut := [⟨0,1,true,(23371/125000)⟩, ⟨1,10,true,(802493/1000000)⟩, ⟨1,13,true,(207299/250000)⟩, ⟨2,12,false,(520681/1000000)⟩, ⟨3,11,true,(67671/500000)⟩, ⟨4,12,true,(69239/500000)⟩, ⟨5,2,false,(874087/1000000)⟩, ⟨6,3,true,(540607/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((33799/250000),(18667/40000)), ((23371/125000),(71793/125000)), ((539827/1000000),(874087/1000000)), ((540607/1000000),(109243/125000)), ((539827/1000000),(174823/200000)), ((539827/1000000),(873579/1000000)), ((449263/1000000),(50799/62500)), ((228261/1000000),(131211/250000)), ((159579/1000000),(456649/1000000)), ((460191/1000000),(390373/500000)), ((802493/1000000),1), ((67671/500000),(236327/500000)), ((69239/500000),(520681/1000000)), ((207299/250000),1)]
def cutGroup9 : List Cut := [⟨7,11,false,(236327/500000)⟩, ⟨8,5,false,(873579/1000000)⟩, ⟨9,6,false,(50799/62500)⟩, ⟨10,7,false,(131211/250000)⟩, ⟨11,9,false,(390373/500000)⟩, ⟨12,7,true,(228261/1000000)⟩, ⟨13,8,true,(159579/1000000)⟩, ⟨14,8,false,(456649/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((135347/1000000),(18667/40000)), ((23371/125000),(71793/125000)), ((539827/1000000),(34961/40000)), ((540607/1000000),(218391/250000)), ((539827/1000000),(34961/40000)), ((540607/1000000),(873579/1000000)), ((449263/1000000),(50799/62500)), ((228261/1000000),(131211/250000)), ((159579/1000000),(456649/1000000)), ((230289/500000),(390373/500000)), ((802493/1000000),1), ((67671/500000),(236327/500000)), ((69239/500000),(520681/1000000)), ((207299/250000),1)]
def cutGroup10 : List Cut := [⟨15,9,true,(230289/500000)⟩, ⟨16,3,false,(873579/1000000)⟩, ⟨16,5,true,(540607/1000000)⟩, ⟨17,4,false,(874087/1000000)⟩, ⟨18,0,true,(135347/1000000)⟩, ⟨20,2,false,(34961/40000)⟩, ⟨21,4,false,(34961/40000)⟩, ⟨22,3,false,(218391/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,5,false,(218391/250000)⟩, ⟨24,4,true,(540607/1000000)⟩, ⟨25,1,false,(574159/1000000)⟩, ⟨26,0,false,(466253/1000000)⟩, ⟨27,6,true,(449301/1000000)⟩, ⟨28,2,true,(540607/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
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
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  exact coordinate_bounds p hbox hs hstate92


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmpmmppm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmppmm
