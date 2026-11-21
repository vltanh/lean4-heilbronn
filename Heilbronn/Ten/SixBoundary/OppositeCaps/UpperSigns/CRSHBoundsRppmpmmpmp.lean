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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmmpm

/-! The scalar contradiction of the CR/SH route BoundsRppmpmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmpmp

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((1627509985161/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-13623756155747/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-10434684703311/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((10873202601/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-55796983/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-1259570460343/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((4199211133387/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((35267489/625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-360419644377/5020000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((4469/250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-452430902851/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2283510299/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1993424843331/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨169, false, (562446165237/1000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨139, false, (173151756926261/251000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010313971/63001000000)⟩, ⟨348, false, (87694299/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (50353569/125500000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (166001407571509/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (536009/1000000)⟩, ⟨349, true, (72190898073739/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10990686029/63001000000)⟩, ⟨24, true, (10990686029/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (562446165237/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((562446165237/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (85815637001039/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((85815637001039/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (173151756926261/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((173151756926261/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52010313971/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52010313971/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (87694299/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((87694299/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52010313971/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52010313971/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (50353569/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((50353569/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52010313971/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52010313971/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 4 5 1 false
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
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (536009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-536009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (72190898073739/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-72190898073739/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (536009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-536009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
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
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (536009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-536009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10990686029/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10990686029/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (10990686029/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10990686029/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 9 0 3 7 8
def clause : Clause := [[(1,[37, 289]), (-1,[378, 29]), (-1,[78, 239]), (-1,[38, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [89, 80, 86, 82, 23], ⟨13, true, (22921/200000)⟩⟩, ⟨.polynomial 1, [90, 61, 84, 69, 13], ⟨28, true, (12273/125000)⟩⟩, ⟨.polynomial 2, [91, 60, 1, 72, 24], ⟨123, true, (116801/1000000)⟩⟩, ⟨.polynomial 3, [61, 51, 60, 54, 9], ⟨136, true, (10961/100000)⟩⟩, ⟨.polynomial 4, [62, 37, 55, 48, 9], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 5, [63, 33, 57, 43, 6], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [4, 51, 77, 74, 15], ⟨38, true, (104889/1000000)⟩⟩, ⟨.polynomial 7, [81, 33, 78, 36, 23], ⟨689, true, (120173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨689, true, (120173/1000000)⟩, ⟨38, true, (104889/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨136, true, (10961/100000)⟩, ⟨123, true, (116801/1000000)⟩, ⟨28, true, (12273/125000)⟩, ⟨13, true, (22921/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 39, 68, 49, 18], ⟨489, true, (10961/100000)⟩⟩, ⟨.polynomial 9, [92, 35, 84, 69, 24], ⟨129, true, (4231/40000)⟩⟩, ⟨.polynomial 10, [88, 1, 81, 50, 29], ⟨589, true, (14403/125000)⟩⟩, ⟨.polynomial 11, [72, 56, 71, 57, 23], ⟨789, true, (120173/1000000)⟩⟩, ⟨.polynomial 12, [58, 99, 73, 94, 79, 91, 29], ⟨237, true, (69713/500000)⟩⟩, ⟨.polynomial 13, [42, 101, 87, 78, 89, 77, 24], ⟨16, true, (69713/500000)⟩⟩, ⟨.polynomial 14, [73, 99, 95, 83, 96, 78, 36], ⟨256, true, (93771/1000000)⟩⟩, ⟨.polynomial 15, [62, 98, 88, 82, 8, 76, 24], ⟨37, true, (132077/1000000)⟩⟩]
def state1 : List Endpoint := [⟨37, true, (132077/1000000)⟩, ⟨256, true, (93771/1000000)⟩, ⟨16, true, (69713/500000)⟩, ⟨237, true, (69713/500000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨589, true, (14403/125000)⟩, ⟨129, true, (4231/40000)⟩, ⟨489, true, (10961/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [97, 10, 58, 15, 95, 74, 21], ⟨47, true, (109607/1000000)⟩⟩, ⟨.polynomial 17, [55, 62, 45, 71, 54, 63, 20], ⟨478, true, (113999/1000000)⟩⟩, ⟨.polynomial 18, [100, 56, 97, 76, 2, 62, 39], ⟨357, true, (173579/1000000)⟩⟩, ⟨.polynomial 19, [101, 49, 99, 69, 18, 51, 24], ⟨67, true, (24659/250000)⟩⟩, ⟨.polynomial 20, [90, 50, 85, 70, 17, 56, 28], ⟨267, true, (98869/1000000)⟩⟩, ⟨.polynomial 21, [109, 13, 85, 92, 106, 12, 30], ⟨46, true, (21837/200000)⟩⟩, ⟨.polynomial 22, [109, 10, 101, 82, 106, 11, 37], ⟨257, true, (5489/50000)⟩⟩, ⟨.polynomial 23, [1, 97, 58], ⟨48, true, (59037/200000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (59037/200000)⟩, ⟨257, true, (5489/50000)⟩, ⟨46, true, (21837/200000)⟩, ⟨267, true, (98869/1000000)⟩, ⟨67, true, (24659/250000)⟩, ⟨357, true, (173579/1000000)⟩, ⟨478, true, (113999/1000000)⟩, ⟨47, true, (109607/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [10, 98, 53], ⟨18, true, (162713/500000)⟩⟩, ⟨.polynomial 25, [5, 99, 50], ⟨78, true, (71159/250000)⟩⟩, ⟨.polynomial 26, [6, 98, 50], ⟨69, true, (71159/250000)⟩⟩, ⟨.polynomial 27, [14, 88, 73], ⟨239, true, (162713/500000)⟩⟩, ⟨.polynomial 28, [7, 90, 53], ⟨278, true, (284869/1000000)⟩⟩, ⟨.polynomial 29, [8, 90, 53], ⟨269, true, (284869/1000000)⟩⟩, ⟨.polynomial 30, [38, 24, 68], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 31, [27, 80, 60], ⟨138, true, (29561/100000)⟩⟩]
def state3 : List Endpoint := [⟨138, true, (29561/100000)⟩, ⟨347, false, (331661/500000)⟩, ⟨269, true, (284869/1000000)⟩, ⟨278, true, (284869/1000000)⟩, ⟨239, true, (162713/500000)⟩, ⟨69, true, (71159/250000)⟩, ⟨78, true, (71159/250000)⟩, ⟨18, true, (162713/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨138, true, (29561/100000)⟩, ⟨347, false, (331661/500000)⟩, ⟨269, true, (284869/1000000)⟩, ⟨278, true, (284869/1000000)⟩, ⟨239, true, (162713/500000)⟩, ⟨69, true, (71159/250000)⟩, ⟨78, true, (71159/250000)⟩, ⟨18, true, (162713/500000)⟩, ⟨48, true, (59037/200000)⟩, ⟨257, true, (5489/50000)⟩, ⟨46, true, (21837/200000)⟩, ⟨67, true, (24659/250000)⟩, ⟨357, true, (173579/1000000)⟩, ⟨478, true, (113999/1000000)⟩, ⟨47, true, (109607/1000000)⟩, ⟨256, true, (93771/1000000)⟩, ⟨16, true, (69713/500000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨129, true, (4231/40000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨38, true, (104889/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨28, true, (12273/125000)⟩, ⟨169, false, (562446165237/1000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (87694299/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (50353569/125500000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (536009/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990686029/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 22, 24, 25, 26, 27, 30, 32, 33, 34, 36, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 56, 57, 59, 60, 61, 62, 65, 66, 67, 70, 71, 72, 73, 75, 76, 78, 80, 81, 82, 85, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 100, 102, 103, 104, 106, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 120, 121] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [59, 58, 19], ⟨389, true, (306173/1000000)⟩⟩, ⟨.polynomial 33, [52, 14, 46], ⟨148, true, (299999/1000000)⟩⟩, ⟨.polynomial 34, [47, 46, 19], ⟨189, true, (306173/1000000)⟩⟩, ⟨.polynomial 35, [76], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 36, [85], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 37, [70], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 57, 84, 20, 85, 59, 54], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [47, 57, 83, 17, 48, 32], ⟨146, false, (659989/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, false, (659989/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨148, true, (299999/1000000)⟩, ⟨389, true, (306173/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 57, 86, 88, 18, 63, 60], ⟨467, true, (12149/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [48, 58, 87, 89, 17, 63, 7], ⟨478, true, (75329/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [48, 3, 85, 90, 95, 25, 12], ⟨267, true, (24029/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [48, 57, 87, 27, 88, 47], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [49, 58, 88, 28, 96, 30, 43], ⟨269, false, (158613/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [50, 59, 89, 29, 95, 69, 67], ⟨456, true, (106731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [51, 60, 90, 30, 88, 11], ⟨689, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 57, 90, 26, 97, 1, 68], ⟨457, true, (106537/1000000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (106537/1000000)⟩, ⟨689, true, (123529/1000000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨269, false, (158613/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨267, true, (24029/200000)⟩, ⟨478, true, (75329/500000)⟩, ⟨467, true, (12149/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [52, 1, 21, 92, 104, 88, 20], ⟨236, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [53, 34, 92, 23, 105, 89, 21], ⟨237, true, (84239/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [53, 82, 87, 1, 27, 30, 2], ⟨567, true, (2911/25000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [52, 76, 86, 1, 42, 39, 55], ⟨78, false, (126981/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 3,8, true⟩, [53, 77, 87, 2, 54, 46], ⟨378, false, (282219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [54, 78, 88, 3, 87, 20], ⟨789, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [9, 64, 89, 11, 93, 8, 75], ⟨457, true, (106837/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [54, 1, 90, 26, 109, 30, 100], ⟨17, true, (117661/1000000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (117661/1000000)⟩, ⟨457, true, (106837/1000000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨378, false, (282219/500000)⟩, ⟨78, false, (126981/200000)⟩, ⟨567, true, (2911/25000)⟩, ⟨237, true, (84239/500000)⟩, ⟨236, true, (117661/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨17, true, (117661/1000000)⟩, ⟨457, true, (106837/1000000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨378, false, (282219/500000)⟩, ⟨78, false, (126981/200000)⟩, ⟨567, true, (2911/25000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨689, true, (123529/1000000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨478, true, (75329/500000)⟩, ⟨467, true, (12149/100000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, true, (29561/100000)⟩, ⟨347, false, (331661/500000)⟩, ⟨239, true, (162713/500000)⟩, ⟨18, true, (162713/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨28, true, (12273/125000)⟩, ⟨169, false, (562446165237/1000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (87694299/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (536009/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990686029/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 7, 9, 10, 14, 15, 16, 17, 18, 19, 20, 24, 25, 28, 31, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 104, 106, 107, 108, 110, 111, 112] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [28, 46, 20, 56, 76, 75, 74], ⟨27, true, (104167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [18, 11, 54, 58, 77, 76, 0], ⟨26, true, (21197/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [19, 12, 55, 59, 60, 22], ⟨136, true, (114149/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [6, 41, 55, 56, 17, 3, 22], ⟨16, true, (44619/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [15, 46, 14, 50, 79, 78, 2], ⟨27, true, (106307/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [29, 45, 14, 51, 33, 60], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [30, 46, 15, 52, 64, 22], ⟨137, true, (7639/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [31, 47, 16, 53, 34, 32], ⟨378, false, (562711/1000000)⟩⟩]
def state7 : List Endpoint := [⟨378, false, (562711/1000000)⟩, ⟨137, true, (7639/62500)⟩, ⟨347, false, (1297/2000)⟩, ⟨27, true, (106307/1000000)⟩, ⟨16, true, (44619/250000)⟩, ⟨136, true, (114149/1000000)⟩, ⟨26, true, (21197/200000)⟩, ⟨27, true, (104167/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [31, 45, 47, 50, 23, 14, 26], ⟨237, true, (44673/250000)⟩⟩, ⟨.polynomial 38, [79, 9, 53], ⟨15, true, (303661/1000000)⟩⟩, ⟨.polynomial 39, [80, 77, 22], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 40, [7, 79, 52], ⟨18, true, (91119/250000)⟩⟩, ⟨.polynomial 41, [18, 74, 69], ⟨234, true, (303661/1000000)⟩⟩, ⟨.polynomial 42, [4, 73, 63], ⟨239, true, (91173/250000)⟩⟩, ⟨.polynomial 43, [11, 66, 55], ⟨138, true, (300149/1000000)⟩⟩, ⟨.polynomial 44, [8, 65, 54], ⟨139, true, (4816/15625)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (4816/15625)⟩, ⟨138, true, (300149/1000000)⟩, ⟨239, true, (91173/250000)⟩, ⟨234, true, (303661/1000000)⟩, ⟨18, true, (91119/250000)⟩, ⟨59, true, (75493/250000)⟩, ⟨15, true, (303661/1000000)⟩, ⟨237, true, (44673/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [68, 67, 23], ⟨389, true, (309529/1000000)⟩⟩, ⟨.polynomial 46, [63, 27, 59], ⟨146, true, (30749/100000)⟩⟩, ⟨.polynomial 47, [64, 27, 58], ⟨148, true, (168329/500000)⟩⟩, ⟨.polynomial 48, [59, 58, 21], ⟨189, true, (309529/1000000)⟩⟩, ⟨.polynomial 49, [78, 73, 77, 13, 14], ⟨136, true, (29263/250000)⟩⟩, ⟨.polynomial 50, [69, 42, 68, 2, 34], ⟨489, true, (27329/200000)⟩⟩, ⟨.polynomial 4, [80, 65, 6, 71, 48], ⟨149, true, (29267/250000)⟩⟩, ⟨.polynomial 5, [81, 63, 8, 69, 47], ⟨137, true, (24557/200000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (24557/200000)⟩, ⟨149, true, (29267/250000)⟩, ⟨489, true, (27329/200000)⟩, ⟨136, true, (29263/250000)⟩, ⟨189, true, (309529/1000000)⟩, ⟨148, true, (168329/500000)⟩, ⟨146, true, (30749/100000)⟩, ⟨389, true, (309529/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [46, 7, 90, 89, 53], ⟨38, true, (108309/1000000)⟩⟩, ⟨.polynomial 7, [93, 5, 91, 66, 58], ⟨689, true, (123943/1000000)⟩⟩, ⟨.polynomial 9, [99, 6, 95, 85, 58], ⟨129, true, (27323/250000)⟩⟩, ⟨.polynomial 11, [87, 10, 86, 77, 58], ⟨789, true, (123943/1000000)⟩⟩, ⟨.polynomial 16, [99, 4, 29, 42, 98, 86, 54], ⟨47, true, (131973/1000000)⟩⟩, ⟨.polynomial 51, [93, 8, 37, 44, 91, 83, 57], ⟨256, true, (114039/1000000)⟩⟩, ⟨.polynomial 19, [102, 72, 20, 83, 44, 35, 56], ⟨67, true, (126157/1000000)⟩⟩, ⟨.polynomial 20, [18, 73, 94, 84, 46, 41, 59], ⟨267, true, (31941/250000)⟩⟩]
def state10 : List Endpoint := [⟨267, true, (31941/250000)⟩, ⟨67, true, (126157/1000000)⟩, ⟨256, true, (114039/1000000)⟩, ⟨47, true, (131973/1000000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨129, true, (27323/250000)⟩, ⟨689, true, (123943/1000000)⟩, ⟨38, true, (108309/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [107, 6, 94, 98, 30, 10, 61], ⟨46, true, (28707/250000)⟩⟩, ⟨.polynomial 23, [0, 101, 78], ⟨48, true, (75207/250000)⟩⟩, ⟨.polynomial 25, [3, 102, 72], ⟨78, true, (312157/1000000)⟩⟩, ⟨.polynomial 26, [4, 102, 72], ⟨69, true, (312157/1000000)⟩⟩, ⟨.polynomial 28, [4, 97, 74], ⟨278, true, (78441/250000)⟩⟩, ⟨.polynomial 29, [5, 97, 74], ⟨269, true, (78441/250000)⟩⟩, ⟨.polynomial 31, [17, 90, 79], ⟨138, true, (75763/250000)⟩⟩, ⟨.polynomial 32, [91, 90, 13], ⟨389, true, (309943/1000000)⟩⟩]
def state11 : List Endpoint := [⟨389, true, (309943/1000000)⟩, ⟨138, true, (75763/250000)⟩, ⟨269, true, (78441/250000)⟩, ⟨278, true, (78441/250000)⟩, ⟨69, true, (312157/1000000)⟩, ⟨78, true, (312157/1000000)⟩, ⟨48, true, (75207/250000)⟩, ⟨46, true, (28707/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨389, true, (309943/1000000)⟩, ⟨138, true, (75763/250000)⟩, ⟨269, true, (78441/250000)⟩, ⟨278, true, (78441/250000)⟩, ⟨69, true, (312157/1000000)⟩, ⟨78, true, (312157/1000000)⟩, ⟨48, true, (75207/250000)⟩, ⟨46, true, (28707/250000)⟩, ⟨67, true, (126157/1000000)⟩, ⟨256, true, (114039/1000000)⟩, ⟨47, true, (131973/1000000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨129, true, (27323/250000)⟩, ⟨38, true, (108309/1000000)⟩, ⟨137, true, (24557/200000)⟩, ⟨149, true, (29267/250000)⟩, ⟨148, true, (168329/500000)⟩, ⟨146, true, (30749/100000)⟩, ⟨239, true, (91173/250000)⟩, ⟨234, true, (303661/1000000)⟩, ⟨18, true, (91119/250000)⟩, ⟨59, true, (75493/250000)⟩, ⟨15, true, (303661/1000000)⟩, ⟨378, false, (562711/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨27, true, (106307/1000000)⟩, ⟨16, true, (44619/250000)⟩, ⟨26, true, (21197/200000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨457, true, (106837/1000000)⟩, ⟨78, false, (126981/200000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨28, true, (12273/125000)⟩, ⟨169, false, (562446165237/1000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (536009/1000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990686029/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 26, 27, 28, 29, 30, 32, 34, 35, 36, 38, 40, 41, 44, 48, 51, 53, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 34, [50, 49, 11], ⟨189, true, (309943/1000000)⟩⟩, ⟨.polynomial 35, [20], ⟨123, true, (303661/1000000)⟩⟩, ⟨.polynomial 36, [24], ⟨13, true, (303661/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [49, 59, 31, 13, 24, 60, 56], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [49, 58, 32, 82, 11, 35, 21], ⟨467, true, (136161/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [50, 59, 33, 83, 11, 63, 21], ⟨478, true, (156619/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [50, 2, 81, 84, 33, 15, 8], ⟨267, true, (68199/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [50, 58, 83, 33, 87, 19, 46], ⟨269, false, (317009/500000)⟩⟩]
def state12 : List Endpoint := [⟨269, false, (317009/500000)⟩, ⟨267, true, (68199/500000)⟩, ⟨478, true, (156619/1000000)⟩, ⟨467, true, (136161/1000000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨189, true, (309943/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [51, 59, 84, 34, 82, 7], ⟨689, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [39, 57, 85, 17, 88, 38, 67], ⟨456, true, (106843/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [52, 1, 14, 86, 93, 83, 28], ⟨236, true, (121827/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [53, 22, 86, 16, 94, 84, 29], ⟨237, true, (189761/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [53, 72, 80, 0, 46, 25, 54], ⟨78, false, (634483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [54, 73, 81, 1, 80, 13], ⟨789, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [54, 69, 83, 84, 39, 24, 19], ⟨67, true, (13893/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [7, 62, 83, 8, 87, 5, 72], ⟨457, true, (106863/1000000)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (106863/1000000)⟩, ⟨67, true, (13893/100000)⟩, ⟨789, true, (61997/500000)⟩, ⟨78, false, (634483/1000000)⟩, ⟨237, true, (189761/1000000)⟩, ⟨236, true, (121827/1000000)⟩, ⟨456, true, (106843/1000000)⟩, ⟨689, true, (61997/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [55, 2, 84, 19, 97, 36, 93], ⟨17, true, (30451/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [41, 12, 80, 82, 100, 99, 42], ⟨26, true, (106589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [42, 13, 81, 83, 84, 32], ⟨136, true, (117133/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [42, 67, 81, 82, 16, 2, 39], ⟨16, true, (95983/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [52, 72, 15, 76, 102, 101, 2], ⟨27, true, (13299/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [57, 71, 15, 77, 87, 22], ⟨137, true, (123143/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [57, 69, 71, 74, 20, 11, 40], ⟨237, true, (3841/20000)⟩⟩, ⟨.polynomial 38, [101, 6, 77], ⟨15, true, (76951/250000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (76951/250000)⟩, ⟨237, true, (3841/20000)⟩, ⟨137, true, (123143/1000000)⟩, ⟨27, true, (13299/125000)⟩, ⟨16, true, (95983/500000)⟩, ⟨136, true, (117133/1000000)⟩, ⟨26, true, (106589/1000000)⟩, ⟨17, true, (30451/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨15, true, (76951/250000)⟩, ⟨237, true, (3841/20000)⟩, ⟨137, true, (123143/1000000)⟩, ⟨27, true, (13299/125000)⟩, ⟨16, true, (95983/500000)⟩, ⟨136, true, (117133/1000000)⟩, ⟨26, true, (106589/1000000)⟩, ⟨17, true, (30451/250000)⟩, ⟨457, true, (106863/1000000)⟩, ⟨67, true, (13893/100000)⟩, ⟨789, true, (61997/500000)⟩, ⟨78, false, (634483/1000000)⟩, ⟨236, true, (121827/1000000)⟩, ⟨456, true, (106843/1000000)⟩, ⟨689, true, (61997/500000)⟩, ⟨478, true, (156619/1000000)⟩, ⟨467, true, (136161/1000000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨149, true, (29267/250000)⟩, ⟨347, false, (1297/2000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (536009/1000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990686029/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 22, 39, 48, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [66, 63, 17], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 40, [5, 65, 40], ⟨18, true, (188983/500000)⟩⟩, ⟨.polynomial 52, [11, 65, 37], ⟨69, true, (32493/100000)⟩⟩, ⟨.polynomial 53, [12, 67, 39], ⟨78, true, (32493/100000)⟩⟩, ⟨.polynomial 41, [16, 62, 57], ⟨234, true, (307827/1000000)⟩⟩, ⟨.polynomial 42, [6, 61, 53], ⟨239, true, (7561/20000)⟩⟩, ⟨.polynomial 43, [11, 56, 45], ⟨138, true, (303133/1000000)⟩⟩, ⟨.polynomial 44, [9, 55, 44], ⟨139, true, (309143/1000000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (309143/1000000)⟩, ⟨138, true, (303133/1000000)⟩, ⟨239, true, (7561/20000)⟩, ⟨234, true, (307827/1000000)⟩, ⟨78, true, (32493/100000)⟩, ⟨69, true, (32493/100000)⟩, ⟨18, true, (188983/500000)⟩, ⟨59, true, (304809/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [58, 57, 22], ⟨389, true, (154997/500000)⟩⟩, ⟨.polynomial 46, [53, 25, 49], ⟨146, true, (322161/1000000)⟩⟩, ⟨.polynomial 47, [54, 25, 48], ⟨148, true, (342619/1000000)⟩⟩, ⟨.polynomial 48, [49, 48, 21], ⟨189, true, (154997/500000)⟩⟩, ⟨.polynomial 49, [66, 63, 65, 14, 33], ⟨136, true, (1831/15625)⟩⟩, ⟨.polynomial 50, [59, 33, 58, 2, 36], ⟨489, true, (34927/250000)⟩⟩, ⟨.polynomial 4, [68, 55, 6, 61, 39], ⟨149, true, (117197/1000000)⟩⟩, ⟨.polynomial 5, [69, 53, 8, 59, 39], ⟨137, true, (123153/1000000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (123153/1000000)⟩, ⟨149, true, (117197/1000000)⟩, ⟨489, true, (34927/250000)⟩, ⟨136, true, (1831/15625)⟩, ⟨189, true, (154997/500000)⟩, ⟨148, true, (342619/1000000)⟩, ⟨146, true, (322161/1000000)⟩, ⟨389, true, (154997/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 7, [80, 4, 78, 55, 47], ⟨689, true, (124001/1000000)⟩⟩, ⟨.polynomial 9, [85, 5, 82, 72, 47], ⟨129, true, (21869/200000)⟩⟩, ⟨.polynomial 11, [74, 9, 73, 66, 47], ⟨789, true, (124001/1000000)⟩⟩, ⟨.polynomial 16, [86, 3, 27, 37, 85, 73, 44], ⟨47, true, (6753/50000)⟩⟩, ⟨.polynomial 51, [80, 7, 33, 39, 78, 72, 46], ⟨256, true, (117107/1000000)⟩⟩, ⟨.polynomial 20, [16, 61, 80, 72, 40, 37, 47], ⟨267, true, (136707/1000000)⟩⟩, ⟨.polynomial 21, [92, 5, 80, 84, 28, 8, 49], ⟨46, true, (57653/500000)⟩⟩, ⟨.polynomial 23, [0, 87, 66], ⟨48, true, (150653/500000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (150653/500000)⟩, ⟨46, true, (57653/500000)⟩, ⟨267, true, (136707/1000000)⟩, ⟨256, true, (117107/1000000)⟩, ⟨47, true, (6753/50000)⟩, ⟨789, true, (124001/1000000)⟩, ⟨129, true, (21869/200000)⟩, ⟨689, true, (124001/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [2, 81, 60], ⟨278, true, (322707/1000000)⟩⟩, ⟨.polynomial 29, [3, 81, 60], ⟨269, true, (322707/1000000)⟩⟩, ⟨.polynomial 31, [13, 76, 65], ⟨138, true, (18949/62500)⟩⟩, ⟨.polynomial 32, [77, 76, 10], ⟨389, true, (310001/1000000)⟩⟩, ⟨.polynomial 34, [66, 65, 9], ⟨189, true, (310001/1000000)⟩⟩, ⟨.polynomial 35, [24], ⟨123, true, (307827/1000000)⟩⟩, ⟨.polynomial 36, [30], ⟨13, true, (76951/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [65, 75, 38, 11, 30, 76, 72], ⟨579, true, (2979/25000)⟩⟩]
def state18 : List Endpoint := [⟨579, true, (2979/25000)⟩, ⟨13, true, (76951/250000)⟩, ⟨123, true, (307827/1000000)⟩, ⟨189, true, (310001/1000000)⟩, ⟨389, true, (310001/1000000)⟩, ⟨138, true, (18949/62500)⟩, ⟨269, true, (322707/1000000)⟩, ⟨278, true, (322707/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 74, 39, 98, 9, 45, 22], ⟨467, true, (17297/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [66, 75, 40, 99, 9, 79, 22], ⟨478, true, (78763/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 2, 97, 100, 40, 13, 8], ⟨267, true, (34631/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [66, 74, 99, 39, 103, 17, 62], ⟨269, false, (634011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [67, 75, 100, 40, 98, 7], ⟨689, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [48, 73, 101, 46, 104, 45, 83], ⟨456, true, (13357/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [68, 1, 35, 102, 109, 99, 32], ⟨236, true, (24649/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [69, 20, 102, 35, 110, 100, 33], ⟨237, true, (12417/62500)⟩⟩]
def state19 : List Endpoint := [⟨237, true, (12417/62500)⟩, ⟨236, true, (24649/200000)⟩, ⟨456, true, (13357/125000)⟩, ⟨689, true, (62001/500000)⟩, ⟨269, false, (634011/1000000)⟩, ⟨267, true, (34631/250000)⟩, ⟨478, true, (78763/500000)⟩, ⟨467, true, (17297/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨237, true, (12417/62500)⟩, ⟨236, true, (24649/200000)⟩, ⟨456, true, (13357/125000)⟩, ⟨689, true, (62001/500000)⟩, ⟨269, false, (634011/1000000)⟩, ⟨267, true, (34631/250000)⟩, ⟨478, true, (78763/500000)⟩, ⟨467, true, (17297/125000)⟩, ⟨579, true, (2979/25000)⟩, ⟨13, true, (76951/250000)⟩, ⟨123, true, (307827/1000000)⟩, ⟨389, true, (310001/1000000)⟩, ⟨138, true, (18949/62500)⟩, ⟨269, true, (322707/1000000)⟩, ⟨278, true, (322707/1000000)⟩, ⟨47, true, (6753/50000)⟩, ⟨149, true, (117197/1000000)⟩, ⟨78, true, (32493/100000)⟩, ⟨18, true, (188983/500000)⟩, ⟨27, true, (13299/125000)⟩, ⟨347, false, (1297/2000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (536009/1000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990686029/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 20, 25, 36, 38, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [28, 46, 52, 0, 51, 11], ⟨789, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [28, 42, 54, 55, 20, 16, 18], ⟨67, true, (70613/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 35, 54, 7, 58, 4, 45], ⟨457, true, (21373/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [29, 6, 16, 56, 67, 21, 64], ⟨16, true, (98959/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [30, 3, 56, 18, 68, 22, 65], ⟨17, true, (30809/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [25, 12, 52, 54, 71, 70, 24], ⟨26, true, (106601/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 44, 13, 48, 71, 70, 0], ⟨27, true, (53197/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [30, 43, 13, 49, 57, 19], ⟨137, true, (3079/25000)⟩⟩]
def state20 : List Endpoint := [⟨137, true, (3079/25000)⟩, ⟨27, true, (53197/500000)⟩, ⟨26, true, (106601/1000000)⟩, ⟨17, true, (30809/250000)⟩, ⟨16, true, (98959/500000)⟩, ⟨457, true, (21373/200000)⟩, ⟨67, true, (70613/500000)⟩, ⟨789, true, (62001/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [70, 3, 48], ⟨15, true, (77309/250000)⟩⟩, ⟨.polynomial 39, [71, 68, 17], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 40, [6, 70, 47], ⟨18, true, (191959/500000)⟩⟩, ⟨.polynomial 52, [9, 70, 44], ⟨69, true, (163613/500000)⟩⟩, ⟨.polynomial 53, [10, 72, 46], ⟨78, true, (163613/500000)⟩⟩, ⟨.polynomial 41, [14, 67, 62], ⟨234, true, (61849/200000)⟩⟩, ⟨.polynomial 42, [14, 66, 60], ⟨239, true, (12021/31250)⟩⟩, ⟨.polynomial 54, [20, 67, 48], ⟨269, true, (81131/250000)⟩⟩]
def state21 : List Endpoint := [⟨269, true, (81131/250000)⟩, ⟨239, true, (12021/31250)⟩, ⟨234, true, (61849/200000)⟩, ⟨78, true, (163613/500000)⟩, ⟨69, true, (163613/500000)⟩, ⟨18, true, (191959/500000)⟩, ⟨59, true, (7629/25000)⟩, ⟨15, true, (77309/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [21, 69, 50], ⟨278, true, (81131/250000)⟩⟩, ⟨.polynomial 44, [9, 63, 52], ⟨139, true, (7729/25000)⟩⟩, ⟨.polynomial 46, [60, 25, 56], ⟨146, true, (40547/125000)⟩⟩, ⟨.polynomial 47, [61, 25, 55], ⟨148, true, (171763/500000)⟩⟩, ⟨.polynomial 49, [70, 67, 69, 12, 40], ⟨136, true, (117187/1000000)⟩⟩, ⟨.polynomial 50, [65, 37, 64, 1, 43], ⟨489, true, (140023/1000000)⟩⟩, ⟨.polynomial 4, [72, 61, 4, 67, 46], ⟨149, true, (293/2500)⟩⟩, ⟨.polynomial 16, [86, 15, 20, 32, 85, 73, 47], ⟨47, true, (8473/62500)⟩⟩]
def state22 : List Endpoint := [⟨47, true, (8473/62500)⟩, ⟨149, true, (293/2500)⟩, ⟨489, true, (140023/1000000)⟩, ⟨136, true, (117187/1000000)⟩, ⟨148, true, (171763/500000)⟩, ⟨146, true, (40547/125000)⟩, ⟨139, true, (7729/25000)⟩, ⟨278, true, (81131/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 51, [80, 3, 26, 34, 78, 72, 49], ⟨256, true, (5881/50000)⟩⟩, ⟨.polynomial 21, [90, 28, 79, 83, 19, 3, 51], ⟨46, true, (115347/1000000)⟩⟩, ⟨.polynomial 23, [0, 86, 67], ⟨48, true, (301347/1000000)⟩⟩, ⟨.polynomial 35, [13], ⟨123, true, (61849/200000)⟩⟩, ⟨.polynomial 36, [19], ⟨13, true, (77309/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [61, 71, 24, 5, 19, 72, 68], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 70, 25, 92, 4, 32, 11], ⟨467, true, (138703/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [62, 71, 26, 93, 4, 75, 11], ⟨478, true, (7883/50000)⟩⟩]
def state23 : List Endpoint := [⟨478, true, (7883/50000)⟩, ⟨467, true, (138703/1000000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨13, true, (77309/250000)⟩, ⟨123, true, (61849/200000)⟩, ⟨48, true, (301347/1000000)⟩, ⟨46, true, (115347/1000000)⟩, ⟨256, true, (5881/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨478, true, (7883/50000)⟩, ⟨467, true, (138703/1000000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨13, true, (77309/250000)⟩, ⟨123, true, (61849/200000)⟩, ⟨256, true, (5881/50000)⟩, ⟨47, true, (8473/62500)⟩, ⟨149, true, (293/2500)⟩, ⟨136, true, (117187/1000000)⟩, ⟨278, true, (81131/250000)⟩, ⟨269, true, (81131/250000)⟩, ⟨239, true, (12021/31250)⟩, ⟨78, true, (163613/500000)⟩, ⟨69, true, (163613/500000)⟩, ⟨18, true, (191959/500000)⟩, ⟨137, true, (3079/25000)⟩, ⟨27, true, (53197/500000)⟩, ⟨26, true, (106601/1000000)⟩, ⟨457, true, (21373/200000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (13357/125000)⟩, ⟨689, true, (62001/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (536009/1000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990686029/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 7, 8, 9, 11, 15, 16, 17, 19, 20, 21, 24, 25, 26, 29, 31, 34, 35, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [28, 2, 55, 58, 17, 5, 10], ⟨267, true, (138861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [28, 22, 14, 57, 63, 54, 12], ⟨236, true, (123947/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [29, 21, 57, 14, 64, 55, 13], ⟨237, true, (201891/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [29, 41, 52, 53, 19, 9, 15], ⟨67, true, (70811/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [29, 25, 14, 53, 64, 18, 61], ⟨16, true, (200713/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [30, 24, 53, 14, 65, 19, 62], ⟨17, true, (123867/1000000)⟩⟩, ⟨.polynomial 38, [64, 0, 43], ⟨15, true, (309867/1000000)⟩⟩, ⟨.polynomial 39, [65, 62, 9], ⟨59, true, (305203/1000000)⟩⟩]
def state24 : List Endpoint := [⟨59, true, (305203/1000000)⟩, ⟨15, true, (309867/1000000)⟩, ⟨17, true, (123867/1000000)⟩, ⟨16, true, (200713/1000000)⟩, ⟨67, true, (70811/500000)⟩, ⟨237, true, (201891/1000000)⟩, ⟨236, true, (123947/1000000)⟩, ⟨267, true, (138861/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [3, 64, 42], ⟨18, true, (386713/1000000)⟩⟩, ⟨.polynomial 52, [5, 64, 40], ⟨69, true, (163811/500000)⟩⟩, ⟨.polynomial 53, [6, 66, 42], ⟨78, true, (163811/500000)⟩⟩, ⟨.polynomial 41, [9, 61, 56], ⟨234, true, (309947/1000000)⟩⟩, ⟨.polynomial 42, [9, 60, 54], ⟨239, true, (387891/1000000)⟩⟩, ⟨.polynomial 54, [12, 61, 44], ⟨269, true, (324861/1000000)⟩⟩, ⟨.polynomial 55, [13, 63, 46], ⟨278, true, (324861/1000000)⟩⟩, ⟨.polynomial 46, [54, 16, 50], ⟨146, true, (324703/1000000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (324703/1000000)⟩, ⟨278, true, (324861/1000000)⟩, ⟨269, true, (324861/1000000)⟩, ⟨239, true, (387891/1000000)⟩, ⟨234, true, (309947/1000000)⟩, ⟨78, true, (163811/500000)⟩, ⟨69, true, (163811/500000)⟩, ⟨18, true, (386713/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 47, [55, 16, 49], ⟨148, true, (17183/50000)⟩⟩, ⟨.polynomial 50, [58, 24, 57, 0, 39], ⟨489, true, (28013/200000)⟩⟩, ⟨.polynomial 16, [77, 33, 36, 21, 76, 64, 41], ⟨47, true, (67871/500000)⟩⟩, ⟨.polynomial 51, [71, 27, 39, 23, 69, 63, 43], ⟨256, true, (117793/1000000)⟩⟩, ⟨.polynomial 21, [81, 41, 70, 74, 37, 2, 45], ⟨46, true, (14419/125000)⟩⟩, ⟨.polynomial 23, [0, 77, 59], ⟨48, true, (37669/125000)⟩⟩, ⟨.polynomial 35, [10], ⟨123, true, (309947/1000000)⟩⟩, ⟨.polynomial 36, [16], ⟨13, true, (309867/1000000)⟩⟩]
def state26 : List Endpoint := [⟨13, true, (309867/1000000)⟩, ⟨123, true, (309947/1000000)⟩, ⟨48, true, (37669/125000)⟩, ⟨46, true, (14419/125000)⟩, ⟨256, true, (117793/1000000)⟩, ⟨47, true, (67871/500000)⟩, ⟨489, true, (28013/200000)⟩, ⟨148, true, (17183/50000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [54, 63, 18, 5, 16, 64, 60], ⟨579, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 62, 19, 83, 4, 45, 9], ⟨467, true, (111/800)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [55, 63, 20, 84, 4, 67, 9], ⟨478, true, (157679/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [55, 2, 82, 85, 44, 7, 13], ⟨267, true, (138933/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [55, 49, 18, 84, 90, 81, 15], ⟨236, true, (124289/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [56, 48, 84, 18, 91, 82, 16], ⟨237, true, (101613/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [56, 68, 79, 80, 46, 11, 19], ⟨67, true, (70851/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [56, 52, 17, 80, 91, 22, 88], ⟨16, true, (10093/50000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (10093/50000)⟩, ⟨67, true, (70851/500000)⟩, ⟨237, true, (101613/500000)⟩, ⟨236, true, (124289/1000000)⟩, ⟨267, true, (138933/1000000)⟩, ⟨478, true, (157679/1000000)⟩, ⟨467, true, (111/800)⟩, ⟨579, true, (14901/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [57, 51, 80, 17, 92, 23, 89], ⟨17, true, (31041/250000)⟩⟩, ⟨.polynomial 38, [91, 0, 70], ⟨15, true, (77541/250000)⟩⟩, ⟨.polynomial 39, [92, 89, 9], ⟨59, true, (38151/125000)⟩⟩, ⟨.polynomial 40, [3, 91, 69], ⟨18, true, (19393/50000)⟩⟩, ⟨.polynomial 53, [5, 92, 68], ⟨78, true, (163851/500000)⟩⟩, ⟨.polynomial 41, [8, 87, 82], ⟨234, true, (310289/1000000)⟩⟩, ⟨.polynomial 42, [8, 86, 80], ⟨239, true, (194613/500000)⟩⟩, ⟨.polynomial 54, [11, 87, 70], ⟨269, true, (324933/1000000)⟩⟩]
def state28 : List Endpoint := [⟨269, true, (324933/1000000)⟩, ⟨239, true, (194613/500000)⟩, ⟨234, true, (310289/1000000)⟩, ⟨78, true, (163851/500000)⟩, ⟨18, true, (19393/50000)⟩, ⟨59, true, (38151/125000)⟩, ⟨15, true, (77541/250000)⟩, ⟨17, true, (31041/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨269, true, (324933/1000000)⟩, ⟨239, true, (194613/500000)⟩, ⟨234, true, (310289/1000000)⟩, ⟨78, true, (163851/500000)⟩, ⟨18, true, (19393/50000)⟩, ⟨59, true, (38151/125000)⟩, ⟨15, true, (77541/250000)⟩, ⟨17, true, (31041/250000)⟩, ⟨267, true, (138933/1000000)⟩, ⟨478, true, (157679/1000000)⟩, ⟨467, true, (111/800)⟩, ⟨13, true, (309867/1000000)⟩, ⟨123, true, (309947/1000000)⟩, ⟨48, true, (37669/125000)⟩, ⟨46, true, (14419/125000)⟩, ⟨149, true, (293/2500)⟩, ⟨136, true, (117187/1000000)⟩, ⟨137, true, (3079/25000)⟩, ⟨27, true, (53197/500000)⟩, ⟨26, true, (106601/1000000)⟩, ⟨457, true, (21373/200000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (13357/125000)⟩, ⟨689, true, (62001/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (536009/1000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990686029/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 16, 17, 18, 19, 47, 48, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [8, 51, 34], ⟨278, true, (324933/1000000)⟩⟩, ⟨.polynomial 46, [42, 11, 38], ⟨146, true, (1299/4000)⟩⟩, ⟨.polynomial 47, [43, 11, 37], ⟨148, true, (343679/1000000)⟩⟩, ⟨.polynomial 16, [64, 20, 23, 14, 63, 51, 28], ⟨47, true, (135819/1000000)⟩⟩, ⟨.polynomial 51, [58, 20, 26, 16, 56, 50, 30], ⟨256, true, (117879/1000000)⟩⟩, ⟨.polynomial 35, [7], ⟨123, true, (310289/1000000)⟩⟩, ⟨.polynomial 36, [12], ⟨13, true, (77541/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [39, 48, 14, 3, 12, 49, 45], ⟨579, true, (119209/1000000)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (119209/1000000)⟩, ⟨13, true, (77541/250000)⟩, ⟨123, true, (310289/1000000)⟩, ⟨256, true, (117879/1000000)⟩, ⟨47, true, (135819/1000000)⟩, ⟨148, true, (343679/1000000)⟩, ⟨146, true, (1299/4000)⟩, ⟨278, true, (324933/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 47, 15, 68, 22, 30, 6], ⟨467, true, (34689/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [40, 48, 16, 69, 22, 52, 6], ⟨478, true, (78841/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [40, 2, 67, 70, 29, 5, 10], ⟨267, true, (27791/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [40, 32, 68, 14, 75, 66, 12], ⟨237, true, (25469/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [40, 52, 63, 64, 30, 8, 15], ⟨67, true, (5669/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [40, 36, 13, 64, 75, 17, 72], ⟨16, true, (20231/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [41, 35, 64, 13, 76, 18, 73], ⟨17, true, (24857/200000)⟩⟩, ⟨.polynomial 38, [75, 0, 54], ⟨15, true, (62057/200000)⟩⟩]
def state30 : List Endpoint := [⟨15, true, (62057/200000)⟩, ⟨17, true, (24857/200000)⟩, ⟨16, true, (20231/100000)⟩, ⟨67, true, (5669/40000)⟩, ⟨237, true, (25469/125000)⟩, ⟨267, true, (27791/200000)⟩, ⟨478, true, (78841/500000)⟩, ⟨467, true, (34689/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [2, 74, 52], ⟨18, true, (38831/100000)⟩⟩, ⟨.polynomial 52, [4, 74, 50], ⟨69, true, (13109/40000)⟩⟩, ⟨.polynomial 53, [5, 76, 52], ⟨78, true, (13109/40000)⟩⟩, ⟨.polynomial 42, [7, 69, 63], ⟨239, true, (48719/125000)⟩⟩, ⟨.polynomial 54, [9, 70, 53], ⟨269, true, (64991/200000)⟩⟩, ⟨.polynomial 55, [10, 72, 55], ⟨278, true, (64991/200000)⟩⟩, ⟨.polynomial 46, [63, 13, 59], ⟨146, true, (81189/250000)⟩⟩, ⟨.polynomial 47, [64, 13, 58], ⟨148, true, (171841/500000)⟩⟩]
def state31 : List Endpoint := [⟨148, true, (171841/500000)⟩, ⟨146, true, (81189/250000)⟩, ⟨278, true, (64991/200000)⟩, ⟨269, true, (64991/200000)⟩, ⟨239, true, (48719/125000)⟩, ⟨78, true, (13109/40000)⟩, ⟨69, true, (13109/40000)⟩, ⟨18, true, (38831/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 16, [85, 41, 44, 17, 84, 72, 49], ⟨47, true, (27171/200000)⟩⟩, ⟨.polynomial 51, [79, 41, 47, 19, 77, 71, 51], ⟨256, true, (737/6250)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (62057/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 66, 12, 87, 41, 49, 4], ⟨467, true, (138757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [59, 67, 13, 88, 41, 71, 4], ⟨478, true, (157683/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [59, 21, 86, 89, 48, 3, 8], ⟨267, true, (34741/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 53, 12, 88, 94, 85, 10], ⟨236, true, (62243/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [60, 52, 88, 12, 95, 86, 11], ⟨237, true, (50989/250000)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (50989/250000)⟩, ⟨236, true, (62243/500000)⟩, ⟨267, true, (34741/250000)⟩, ⟨478, true, (157683/1000000)⟩, ⟨467, true, (138757/1000000)⟩, ⟨13, true, (62057/200000)⟩, ⟨256, true, (737/6250)⟩, ⟨47, true, (27171/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨237, true, (50989/250000)⟩, ⟨236, true, (62243/500000)⟩, ⟨267, true, (34741/250000)⟩, ⟨478, true, (157683/1000000)⟩, ⟨467, true, (138757/1000000)⟩, ⟨13, true, (62057/200000)⟩, ⟨47, true, (27171/200000)⟩, ⟨278, true, (64991/200000)⟩, ⟨269, true, (64991/200000)⟩, ⟨78, true, (13109/40000)⟩, ⟨18, true, (38831/100000)⟩, ⟨149, true, (293/2500)⟩, ⟨137, true, (3079/25000)⟩, ⟨27, true, (53197/500000)⟩, ⟨26, true, (106601/1000000)⟩, ⟨457, true, (21373/200000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (13357/125000)⟩, ⟨689, true, (62001/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990686029/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 7, 10, 11, 13, 15, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [23, 32, 42, 43, 13, 6, 9], ⟨67, true, (141733/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [23, 19, 9, 43, 53, 11, 50], ⟨16, true, (50621/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [24, 18, 43, 9, 54, 12, 51], ⟨17, true, (124333/1000000)⟩⟩, ⟨.polynomial 38, [53, 0, 34], ⟨15, true, (310333/1000000)⟩⟩, ⟨.polynomial 40, [2, 52, 33], ⟨18, true, (97121/250000)⟩⟩, ⟨.polynomial 52, [4, 52, 31], ⟨69, true, (327733/1000000)⟩⟩, ⟨.polynomial 53, [5, 54, 33], ⟨78, true, (327733/1000000)⟩⟩, ⟨.polynomial 41, [8, 50, 45], ⟨234, true, (155243/500000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (155243/500000)⟩, ⟨78, true, (327733/1000000)⟩, ⟨69, true, (327733/1000000)⟩, ⟨18, true, (97121/250000)⟩, ⟨15, true, (310333/1000000)⟩, ⟨17, true, (124333/1000000)⟩, ⟨16, true, (50621/250000)⟩, ⟨67, true, (141733/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 42, [8, 49, 44], ⟨239, true, (97489/250000)⟩⟩, ⟨.polynomial 54, [11, 50, 35], ⟨269, true, (81241/250000)⟩⟩, ⟨.polynomial 46, [43, 14, 40], ⟨146, true, (324757/1000000)⟩⟩, ⟨.polynomial 47, [44, 14, 39], ⟨148, true, (343683/1000000)⟩⟩, ⟨.polynomial 50, [47, 23, 46, 0, 31], ⟨489, true, (17509/125000)⟩⟩, ⟨.polynomial 16, [64, 25, 28, 18, 63, 52, 33], ⟨47, true, (13587/100000)⟩⟩, ⟨.polynomial 21, [67, 32, 57, 60, 28, 1, 36], ⟨46, true, (115353/1000000)⟩⟩, ⟨.polynomial 35, [7], ⟨123, true, (155243/500000)⟩⟩]
def state34 : List Endpoint := [⟨123, true, (155243/500000)⟩, ⟨46, true, (115353/1000000)⟩, ⟨47, true, (13587/100000)⟩, ⟨489, true, (17509/125000)⟩, ⟨148, true, (343683/1000000)⟩, ⟨146, true, (324757/1000000)⟩, ⟨269, true, (81241/250000)⟩, ⟨239, true, (97489/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 36, [12], ⟨13, true, (310333/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 48, 14, 67, 2, 34, 6], ⟨467, true, (69379/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [42, 36, 12, 66, 72, 63, 9], ⟨236, true, (31127/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [43, 35, 66, 12, 73, 64, 10], ⟨237, true, (40807/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [43, 52, 62, 63, 33, 6, 13], ⟨67, true, (17717/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [43, 39, 11, 63, 73, 16, 70], ⟨16, true, (202551/1000000)⟩⟩, ⟨.polynomial 40, [0, 70, 51], ⟨18, true, (388551/1000000)⟩⟩, ⟨.polynomial 52, [2, 70, 49], ⟨69, true, (40967/125000)⟩⟩]
def state35 : List Endpoint := [⟨69, true, (40967/125000)⟩, ⟨18, true, (388551/1000000)⟩, ⟨16, true, (202551/1000000)⟩, ⟨67, true, (17717/125000)⟩, ⟨237, true, (40807/200000)⟩, ⟨236, true, (31127/250000)⟩, ⟨467, true, (69379/500000)⟩, ⟨13, true, (310333/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨69, true, (40967/125000)⟩, ⟨18, true, (388551/1000000)⟩, ⟨67, true, (17717/125000)⟩, ⟨237, true, (40807/200000)⟩, ⟨236, true, (31127/250000)⟩, ⟨467, true, (69379/500000)⟩, ⟨13, true, (310333/1000000)⟩, ⟨123, true, (155243/500000)⟩, ⟨148, true, (343683/1000000)⟩, ⟨137, true, (3079/25000)⟩, ⟨27, true, (53197/500000)⟩, ⟨457, true, (21373/200000)⟩, ⟨789, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 3, 4, 5, 6, 7, 8, 12, 36, 37, 39, 40, 42, 44, 45, 46, 47, 48, 50, 51, 53, 54, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 78] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 53, [2, 35, 20], ⟨78, true, (40967/125000)⟩⟩, ⟨.polynomial 41, [5, 33, 28], ⟨234, true, (77627/250000)⟩⟩, ⟨.polynomial 42, [5, 32, 27], ⟨239, true, (78007/200000)⟩⟩, ⟨.polynomial 46, [27, 8, 25], ⟨146, true, (162379/500000)⟩⟩, ⟨.polynomial 16, [42, 13, 15, 10, 41, 32, 18], ⟨47, true, (33969/250000)⟩⟩, ⟨.polynomial 20, [3, 27, 38, 31, 12, 10, 20], ⟨267, true, (34743/250000)⟩⟩, ⟨.polynomial 29, [0, 36, 25], ⟨269, true, (81243/250000)⟩⟩, ⟨.polynomial 35, [5], ⟨123, true, (77627/250000)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (77627/250000)⟩, ⟨269, true, (81243/250000)⟩, ⟨267, true, (34743/250000)⟩, ⟨47, true, (33969/250000)⟩, ⟨146, true, (162379/500000)⟩, ⟨239, true, (78007/200000)⟩, ⟨234, true, (77627/250000)⟩, ⟨78, true, (40967/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [26, 21, 8, 43, 48, 42, 5], ⟨236, true, (31129/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [26, 32, 40, 41, 19, 4, 8], ⟨67, true, (141737/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [26, 23, 3, 41, 49, 11, 46], ⟨16, true, (202579/1000000)⟩⟩, ⟨.polynomial 40, [0, 46, 32], ⟨18, true, (388579/1000000)⟩⟩, ⟨.polynomial 53, [2, 47, 32], ⟨78, true, (327737/1000000)⟩⟩, ⟨.polynomial 41, [4, 45, 40], ⟨234, true, (77629/250000)⟩⟩, ⟨.polynomial 20, [0, 36, 47, 40, 6, 19, 29], ⟨267, true, (4343/31250)⟩⟩, ⟨.polynomial 28, [0, 46, 35], ⟨278, true, (20311/62500)⟩⟩]
def state37 : List Endpoint := [⟨278, true, (20311/62500)⟩, ⟨267, true, (4343/31250)⟩, ⟨234, true, (77629/250000)⟩, ⟨78, true, (327737/1000000)⟩, ⟨18, true, (388579/1000000)⟩, ⟨16, true, (202579/1000000)⟩, ⟨67, true, (141737/1000000)⟩, ⟨236, true, (31129/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨278, true, (20311/62500)⟩, ⟨267, true, (4343/31250)⟩, ⟨78, true, (327737/1000000)⟩, ⟨18, true, (388579/1000000)⟩, ⟨146, true, (162379/500000)⟩, ⟨148, true, (343683/1000000)⟩, ⟨789, true, (62001/500000)⟩, ⟨289, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 3, 4, 12, 24, 28, 32, 35, 43, 44, 45, 46, 48, 51, 52, 55] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 29, [1, 12, 8], ⟨269, true, (20311/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [8, 7, 13, 1, 17, 4, 16], ⟨17, true, (62181/500000)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (62181/500000)⟩, ⟨269, true, (20311/62500)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor2 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-343683/1000000),[])]
def factor3 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-62181/500000),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-162379/500000),[])]
def factor5 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-327737/1000000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-20311/62500),[])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation12
def factor12 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor13 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (343683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((343683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (62181/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((62181/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (162379/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((162379/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (327737/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((327737/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (20311/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((20311/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation12.terms (by simpa [CoordinateRelation12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation12.terms) hs (by decide +kernel) hr
    unfold factor12
    norm_num [CoordinateRelation12.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(470329/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((448481/1000000),(169627/200000)), ((43301/200000),(551737/1000000)), ((43301/200000),(110777/200000)), ((225621/500000),(156699/200000)), ((163501/200000),1), ((31/251),(133203/250000)), ((31/251),(528279/1000000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(470329/1000000)), ((536009/1000000),(220/251)), ((21441/40000),(220/251)), ((536009/1000000),(220/251)), ((536009/1000000),(220/251)), ((89223/200000),(424077/500000)), ((43301/200000),(551737/1000000)), ((43301/200000),(110777/200000)), ((112647/250000),(156699/200000)), ((163501/200000),1), ((31/251),(133203/250000)), ((31/251),(528279/1000000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(163501/200000)⟩, ⟨1,3,true,(21441/40000)⟩, ⟨2,11,false,(133203/250000)⟩, ⟨3,8,true,(82579/500000)⟩, ⟨4,7,false,(551737/1000000)⟩, ⟨5,7,true,(43301/200000)⟩, ⟨6,6,true,(89223/200000)⟩, ⟨7,8,true,(43301/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(470329/1000000)), ((21441/40000),(220/251)), ((107207/200000),(220/251)), ((21441/40000),(220/251)), ((107207/200000),(220/251)), ((448481/1000000),(169627/200000)), ((43301/200000),(551737/1000000)), ((43301/200000),(110777/200000)), ((225621/500000),(156699/200000)), ((163501/200000),1), ((31/251),(133203/250000)), ((31/251),(528279/1000000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,9,true,(225621/500000)⟩, ⟨9,6,true,(448481/1000000)⟩, ⟨10,5,true,(21441/40000)⟩, ⟨11,4,true,(21441/40000)⟩, ⟨12,2,true,(21441/40000)⟩, ⟨1,3,true,(107207/200000)⟩, ⟨13,6,false,(169627/200000)⟩, ⟨10,5,true,(107207/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨11,4,true,(107207/200000)⟩, ⟨12,2,true,(107207/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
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
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  exact coordinate_bounds p hbox hs hstate38


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmpmp
