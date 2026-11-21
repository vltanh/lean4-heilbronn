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

/-! The scalar contradiction of the CR/SH route Rppmpmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (5,6,8) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) false] ++ base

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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010313971/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (99844731/251000000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨25, false, (166001407571509/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990686029/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (171158828926261/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((171158828926261/251000000000000))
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
    cap_seed hs (2,1,9) false (130801579/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((130801579/251000000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,1,9) false (99844731/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((99844731/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,3,9) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52510538899/63001000000))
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
    cap_seed hs (0,2,9) true (9951691311/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((9951691311/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (88892181/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((88892181/251000000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (569776493/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-569776493/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (536009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-536009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (-1,[167, 29]), (1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (-1,[178, 249]), (1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 6 0 2 8 9
def clause : Clause := [[(-1,[28, 469]), (1,[289, 46]), (-1,[89, 246]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 6 0 5 8 9
def clause : Clause := [[(1,[58, 469]), (-1,[589, 46]), (-1,[89, 456]), (-1,[59, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 0 2 7 9
def clause : Clause := [[(1,[27, 689]), (-1,[279, 68]), (-1,[79, 268]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(1,[134, 269]), (-1,[149, 236]), (-1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(-1,[128, 369]), (-1,[189, 236]), (1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(1,[17]), (1,[78]), (-1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (-1,[68, 478]), (1,[78, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.1
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 60, 49], ⟨27, false, (62317/200000)⟩⟩, ⟨.polynomial 1, [4, 43, 28], ⟨136, false, (63/125)⟩⟩, ⟨.polynomial 2, [78, 69, 76, 74, 23], ⟨13, true, (22921/200000)⟩⟩, ⟨.polynomial 3, [79, 62, 76, 74, 20], ⟨28, true, (54283/500000)⟩⟩, ⟨.polynomial 4, [80, 51, 1, 62, 22], ⟨123, true, (116801/1000000)⟩⟩, ⟨.polynomial 5, [52, 46, 51, 48, 10], ⟨136, true, (10961/100000)⟩⟩, ⟨.polynomial 6, [61, 31, 57, 39, 7], ⟨127, true, (5033/50000)⟩⟩, ⟨.polynomial 7, [54, 37, 50, 46, 11], ⟨149, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (2259/20000)⟩, ⟨127, true, (5033/50000)⟩, ⟨136, true, (10961/100000)⟩, ⟨123, true, (116801/1000000)⟩, ⟨28, true, (54283/500000)⟩, ⟨13, true, (22921/200000)⟩, ⟨136, false, (63/125)⟩, ⟨27, false, (62317/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 33, 52, 41, 9], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [55, 35, 50, 43, 7], ⟨469, true, (25741/250000)⟩⟩, ⟨.polynomial 10, [79, 39, 69, 46, 23], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 11, [79, 60, 71, 63, 30], ⟨479, true, (119759/1000000)⟩⟩, ⟨.polynomial 12, [72, 60, 71, 61, 31], ⟨789, true, (5683/31250)⟩⟩, ⟨.polynomial 13, [78, 2, 72, 48, 27], ⟨589, true, (113071/1000000)⟩⟩, ⟨.polynomial 14, [68, 73, 4, 10, 66, 75, 29], ⟨269, true, (145239/1000000)⟩⟩, ⟨.polynomial 15, [42, 90, 76, 70, 78, 69, 24], ⟨16, true, (69713/500000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (69713/500000)⟩, ⟨269, true, (145239/1000000)⟩, ⟨589, true, (113071/1000000)⟩, ⟨789, true, (5683/31250)⟩, ⟨479, true, (119759/1000000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨469, true, (25741/250000)⟩, ⟨137, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [0, 65, 44, 89, 80, 1, 24], ⟨67, true, (6287/62500)⟩⟩, ⟨.polynomial 17, [51, 66, 45, 69, 50, 2, 25], ⟨467, true, (140269/1000000)⟩⟩, ⟨.polynomial 18, [51, 66, 43, 70, 50, 67, 26], ⟨478, true, (8207/50000)⟩⟩, ⟨.polynomial 19, [89, 10, 56, 16, 85, 66, 23], ⟨47, true, (109607/1000000)⟩⟩, ⟨.polynomial 20, [16, 10, 79, 74, 93, 51, 27], ⟨46, true, (115993/1000000)⟩⟩, ⟨.polynomial 21, [7, 0, 80, 59, 86, 52, 34], ⟨469, true, (118203/1000000)⟩⟩, ⟨.polynomial 22, [71, 85, 82, 73, 95, 47, 22], ⟨27, true, (114151/1000000)⟩⟩, ⟨.polynomial 23, [72, 84, 83, 73, 96, 46, 22], ⟨689, true, (13879/100000)⟩⟩]
def state2 : List Endpoint := [⟨689, true, (13879/100000)⟩, ⟨27, true, (114151/1000000)⟩, ⟨469, true, (118203/1000000)⟩, ⟨46, true, (115993/1000000)⟩, ⟨47, true, (109607/1000000)⟩, ⟨478, true, (8207/50000)⟩, ⟨467, true, (140269/1000000)⟩, ⟨67, true, (6287/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [82, 50, 79, 65, 19, 2, 30], ⟨269, true, (80717/500000)⟩⟩, ⟨.polynomial 25, [83, 49, 72, 74, 20, 13, 35], ⟨379, true, (59599/500000)⟩⟩, ⟨.polynomial 26, [3, 86, 75], ⟨29, true, (300151/1000000)⟩⟩, ⟨.polynomial 27, [7, 87, 15], ⟨49, true, (161183/500000)⟩⟩, ⟨.polynomial 28, [12, 89, 55], ⟨18, true, (162713/500000)⟩⟩, ⟨.polynomial 29, [12, 90, 52], ⟨78, true, (4478/15625)⟩⟩, ⟨.polynomial 30, [13, 90, 52], ⟨69, true, (4478/15625)⟩⟩, ⟨.polynomial 31, [91, 42, 18], ⟨78, false, (601639/1000000)⟩⟩]
def state3 : List Endpoint := [⟨78, false, (601639/1000000)⟩, ⟨69, true, (4478/15625)⟩, ⟨78, true, (4478/15625)⟩, ⟨18, true, (162713/500000)⟩, ⟨49, true, (161183/500000)⟩, ⟨29, true, (300151/1000000)⟩, ⟨379, true, (59599/500000)⟩, ⟨269, true, (80717/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨78, false, (601639/1000000)⟩, ⟨69, true, (4478/15625)⟩, ⟨78, true, (4478/15625)⟩, ⟨18, true, (162713/500000)⟩, ⟨49, true, (161183/500000)⟩, ⟨29, true, (300151/1000000)⟩, ⟨379, true, (59599/500000)⟩, ⟨269, true, (80717/500000)⟩, ⟨689, true, (13879/100000)⟩, ⟨27, true, (114151/1000000)⟩, ⟨46, true, (115993/1000000)⟩, ⟨47, true, (109607/1000000)⟩, ⟨478, true, (8207/50000)⟩, ⟨467, true, (140269/1000000)⟩, ⟨67, true, (6287/62500)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (5033/50000)⟩, ⟨136, true, (10961/100000)⟩, ⟨28, true, (54283/500000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010313971/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (99844731/251000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990686029/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 23, 24, 25, 26, 28, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 51, 52, 55, 56, 57, 59, 60, 62, 63, 65, 67, 68, 71, 72, 73, 74, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 102, 106, 107, 108] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [17, 54, 38], ⟨129, true, (14333/50000)⟩⟩, ⟨.polynomial 33, [56, 8, 9], ⟨289, true, (49153/125000)⟩⟩, ⟨.polynomial 34, [27, 17, 46], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 35, [21, 53, 43], ⟨138, true, (29561/100000)⟩⟩, ⟨.polynomial 36, [48, 17, 45], ⟨146, true, (326269/1000000)⟩⟩, ⟨.polynomial 37, [49, 17, 44], ⟨148, true, (17507/50000)⟩⟩, ⟨.polynomial 38, [54, 6], ⟨38, true, (28729/250000)⟩⟩, ⟨.polynomial 39, [1, 27], ⟨489, true, (14593/125000)⟩⟩]
def state4 : List Endpoint := [⟨489, true, (14593/125000)⟩, ⟨38, true, (28729/250000)⟩, ⟨148, true, (17507/50000)⟩, ⟨146, true, (326269/1000000)⟩, ⟨138, true, (29561/100000)⟩, ⟨347, false, (331661/500000)⟩, ⟨289, true, (49153/125000)⟩, ⟨129, true, (14333/50000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [70], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 41, [79], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 42, [63], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,1, false⟩, [46, 65, 75, 20, 47, 42], ⟨17, false, (63057/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [47, 66, 76, 21, 31, 42], ⟨78, false, (105713/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [48, 67, 77, 22, 84, 73, 58], ⟨457, true, (61577/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [49, 68, 78, 23, 18, 70], ⟨479, true, (15983/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [50, 69, 79, 24, 78, 13], ⟨789, true, (40641/200000)⟩⟩]
def state5 : List Endpoint := [⟨789, true, (40641/200000)⟩, ⟨479, true, (15983/125000)⟩, ⟨457, true, (61577/500000)⟩, ⟨78, false, (105713/200000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [49, 60, 83, 27, 84, 61, 58], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [49, 60, 82, 27, 91, 79, 78], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [50, 61, 83, 28, 51, 39], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [6, 56, 84, 33, 23, 4, 11], ⟨469, true, (154879/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [7, 57, 85, 34, 83, 4], ⟨689, true, (157861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 1,9, false⟩, [51, 0, 22, 86, 52, 41], ⟨169, false, (558383/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 65, 77, 80, 31, 33, 24], ⟨67, true, (67593/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [51, 66, 78, 81, 77, 8, 7], ⟨679, true, (113441/1000000)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (113441/1000000)⟩, ⟨67, true, (67593/500000)⟩, ⟨169, false, (558383/1000000)⟩, ⟨689, true, (157861/1000000)⟩, ⟨469, true, (154879/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨579, true, (28993/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [51, 62, 78, 41, 6, 42, 73], ⟨367, true, (100063/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [52, 63, 79, 42, 83, 20, 5], ⟨467, true, (73291/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [53, 64, 80, 43, 83, 20, 18], ⟨478, true, (23419/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [24, 1, 2, 79, 80, 42], ⟨136, true, (121539/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [52, 8, 77, 80, 102, 101, 33], ⟨26, true, (125511/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [53, 9, 78, 81, 20, 88, 28], ⟨126, true, (61763/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [52, 9, 79, 80, 20, 33, 96], ⟨16, true, (167551/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [12, 72, 5, 75, 90, 1], ⟨127, true, (23809/200000)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (23809/200000)⟩, ⟨16, true, (167551/1000000)⟩, ⟨126, true, (61763/200000)⟩, ⟨26, true, (125511/1000000)⟩, ⟨136, true, (121539/1000000)⟩, ⟨478, true, (23419/125000)⟩, ⟨467, true, (73291/500000)⟩, ⟨367, true, (100063/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨127, true, (23809/200000)⟩, ⟨16, true, (167551/1000000)⟩, ⟨126, true, (61763/200000)⟩, ⟨26, true, (125511/1000000)⟩, ⟨136, true, (121539/1000000)⟩, ⟨478, true, (23419/125000)⟩, ⟨467, true, (73291/500000)⟩, ⟨367, true, (100063/1000000)⟩, ⟨679, true, (113441/1000000)⟩, ⟨67, true, (67593/500000)⟩, ⟨169, false, (558383/1000000)⟩, ⟨689, true, (157861/1000000)⟩, ⟨469, true, (154879/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨579, true, (28993/250000)⟩, ⟨789, true, (40641/200000)⟩, ⟨479, true, (15983/125000)⟩, ⟨457, true, (61577/500000)⟩, ⟨78, false, (105713/200000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (28729/250000)⟩, ⟨138, true, (29561/100000)⟩, ⟨29, true, (300151/1000000)⟩, ⟨379, true, (59599/500000)⟩, ⟨47, true, (109607/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 37, 38, 43, 48, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 99, 101, 103, 104, 106] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [30, 44, 5, 49, 33, 55], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [31, 45, 6, 50, 58, 25], ⟨137, true, (7639/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [12, 10, 45, 48, 73, 5, 27], ⟨27, true, (33229/250000)⟩⟩, ⟨.polynomial 43, [68, 44], ⟨289, true, (42641/100000)⟩⟩, ⟨.polynomial 0, [1, 70, 62], ⟨29, true, (79729/250000)⟩⟩, ⟨.polynomial 44, [32, 71, 21], ⟨49, true, (330471/1000000)⟩⟩, ⟨.polynomial 45, [75, 72, 20], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 46, [8, 74, 52], ⟨18, true, (353551/1000000)⟩⟩]
def state8 : List Endpoint := [⟨18, true, (353551/1000000)⟩, ⟨59, true, (75493/250000)⟩, ⟨49, true, (330471/1000000)⟩, ⟨29, true, (79729/250000)⟩, ⟨289, true, (42641/100000)⟩, ⟨27, true, (33229/250000)⟩, ⟨137, true, (7639/62500)⟩, ⟨347, false, (1297/2000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [17, 75, 50], ⟨78, true, (160593/500000)⟩⟩, ⟨.polynomial 48, [22, 71, 65], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 49, [12, 69, 55], ⟨128, true, (98963/200000)⟩⟩, ⟨.polynomial 50, [11, 69, 54], ⟨129, true, (61009/200000)⟩⟩, ⟨.polynomial 51, [68, 65, 24], ⟨349, true, (340879/1000000)⟩⟩, ⟨.polynomial 1, [17, 67, 58], ⟨138, true, (307539/1000000)⟩⟩, ⟨.polynomial 52, [12, 40, 57], ⟨139, true, (167211/500000)⟩⟩, ⟨.polynomial 53, [22, 69, 57], ⟨378, true, (286063/1000000)⟩⟩]
def state9 : List Endpoint := [⟨378, true, (286063/1000000)⟩, ⟨139, true, (167211/500000)⟩, ⟨138, true, (307539/1000000)⟩, ⟨349, true, (340879/1000000)⟩, ⟨129, true, (61009/200000)⟩, ⟨128, true, (98963/200000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (160593/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [65, 22, 62], ⟨146, true, (166291/500000)⟩⟩, ⟨.polynomial 55, [66, 22, 61], ⟨148, true, (46669/125000)⟩⟩, ⟨.polynomial 56, [64, 61, 26], ⟨169, true, (299441/1000000)⟩⟩, ⟨.polynomial 57, [63, 62, 34], ⟨189, true, (77841/200000)⟩⟩, ⟨.polynomial 3, [92, 85, 15, 43, 60], ⟨28, true, (60703/500000)⟩⟩, ⟨.polynomial 58, [72, 49, 71, 3, 41], ⟨489, true, (147797/1000000)⟩⟩, ⟨.polynomial 6, [85, 66, 11, 71, 52], ⟨127, true, (63657/500000)⟩⟩, ⟨.polynomial 7, [80, 70, 8, 75, 55], ⟨149, true, (120759/1000000)⟩⟩]
def state10 : List Endpoint := [⟨149, true, (120759/1000000)⟩, ⟨127, true, (63657/500000)⟩, ⟨489, true, (147797/1000000)⟩, ⟨28, true, (60703/500000)⟩, ⟨189, true, (77841/200000)⟩, ⟨169, true, (299441/1000000)⟩, ⟨148, true, (46669/125000)⟩, ⟨146, true, (166291/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 8, [81, 68, 10, 73, 54], ⟨137, true, (61849/500000)⟩⟩, ⟨.polynomial 11, [19, 83, 91, 85, 66], ⟨479, true, (129379/1000000)⟩⟩, ⟨.polynomial 59, [2, 39, 11, 88, 13, 28, 59], ⟨269, true, (171563/1000000)⟩⟩, ⟨.polynomial 17, [10, 85, 73, 87, 76, 0, 62], ⟨467, true, (154529/1000000)⟩⟩, ⟨.polynomial 18, [77, 24, 72, 88, 10, 86, 63], ⟨478, true, (103643/500000)⟩⟩, ⟨.polynomial 19, [99, 4, 46, 50, 98, 86, 61], ⟨47, true, (137347/1000000)⟩⟩, ⟨.polynomial 60, [9, 83, 95, 43, 25, 84, 64], ⟨36, true, (27709/200000)⟩⟩, ⟨.polynomial 61, [20, 84, 11, 44, 19, 85, 65], ⟨136, true, (27273/200000)⟩⟩]
def state11 : List Endpoint := [⟨136, true, (27273/200000)⟩, ⟨36, true, (27709/200000)⟩, ⟨47, true, (137347/1000000)⟩, ⟨478, true, (103643/500000)⟩, ⟨467, true, (154529/1000000)⟩, ⟨269, true, (171563/1000000)⟩, ⟨479, true, (129379/1000000)⟩, ⟨137, true, (61849/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨136, true, (27273/200000)⟩, ⟨36, true, (27709/200000)⟩, ⟨47, true, (137347/1000000)⟩, ⟨478, true, (103643/500000)⟩, ⟨467, true, (154529/1000000)⟩, ⟨479, true, (129379/1000000)⟩, ⟨149, true, (120759/1000000)⟩, ⟨127, true, (63657/500000)⟩, ⟨489, true, (147797/1000000)⟩, ⟨28, true, (60703/500000)⟩, ⟨169, true, (299441/1000000)⟩, ⟨378, true, (286063/1000000)⟩, ⟨128, true, (98963/200000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (160593/500000)⟩, ⟨18, true, (353551/1000000)⟩, ⟨59, true, (75493/250000)⟩, ⟨29, true, (79729/250000)⟩, ⟨347, false, (1297/2000)⟩, ⟨16, true, (167551/1000000)⟩, ⟨67, true, (67593/500000)⟩, ⟨689, true, (157861/1000000)⟩, ⟨469, true, (154879/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨457, true, (61577/500000)⟩, ⟨78, false, (105713/200000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 16, 21, 22, 23, 24, 25, 27, 31, 33, 41, 43, 44, 45, 49, 50, 51, 52, 53, 54, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [9, 22, 66, 63, 17, 49, 35], ⟨46, true, (128927/1000000)⟩⟩, ⟨.polynomial 22, [60, 16, 68, 13, 18, 46, 31], ⟨27, true, (39799/250000)⟩⟩, ⟨.polynomial 24, [15, 12, 66, 56, 31, 24, 36], ⟨269, true, (209337/1000000)⟩⟩, ⟨.polynomial 25, [16, 47, 61, 62, 32, 8, 41], ⟨379, true, (7343/50000)⟩⟩, ⟨.polynomial 26, [2, 71, 63], ⟨29, true, (86299/250000)⟩⟩, ⟨.polynomial 62, [7, 74, 55], ⟨14, true, (323347/1000000)⟩⟩, ⟨.polynomial 63, [5, 74, 55], ⟨48, true, (314927/1000000)⟩⟩, ⟨.polynomial 27, [9, 74, 12], ⟨49, true, (179863/500000)⟩⟩]
def state12 : List Endpoint := [⟨49, true, (179863/500000)⟩, ⟨48, true, (314927/1000000)⟩, ⟨14, true, (323347/1000000)⟩, ⟨29, true, (86299/250000)⟩, ⟨379, true, (7343/50000)⟩, ⟨269, true, (209337/1000000)⟩, ⟨27, true, (39799/250000)⟩, ⟨46, true, (128927/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [34, 33, 53], ⟨18, false, (15017/20000)⟩⟩, ⟨.polynomial 32, [16, 68, 53], ⟨129, true, (156657/500000)⟩⟩, ⟨.polynomial 33, [70, 7, 31], ⟨289, true, (230099/500000)⟩⟩, ⟨.polynomial 35, [11, 66, 57], ⟨138, true, (64473/200000)⟩⟩, ⟨.polynomial 36, [62, 16, 59], ⟨146, true, (340529/1000000)⟩⟩, ⟨.polynomial 37, [63, 16, 58], ⟨148, true, (196643/500000)⟩⟩, ⟨.polynomial 38, [25, 39], ⟨38, true, (138259/1000000)⟩⟩, ⟨.polynomial 40, [28], ⟨123, true, (75493/250000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (75493/250000)⟩, ⟨38, true, (138259/1000000)⟩, ⟨148, true, (196643/500000)⟩, ⟨146, true, (340529/1000000)⟩, ⟨138, true, (64473/200000)⟩, ⟨289, true, (230099/500000)⟩, ⟨129, true, (156657/500000)⟩, ⟨18, false, (15017/20000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [58, 75, 83, 14, 25, 55], ⟨78, false, (105233/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [59, 76, 84, 15, 18, 40, 71], ⟨367, true, (52903/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [60, 77, 85, 16, 10, 79], ⟨479, true, (134847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [61, 78, 86, 17, 85, 8], ⟨789, true, (107861/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [60, 70, 89, 22, 36, 71, 68], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [12, 67, 89, 40, 93, 5, 86], ⟨236, true, (118883/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [5, 65, 90, 42, 14, 3, 30], ⟨469, true, (177921/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 66, 91, 43, 89, 3], ⟨689, true, (160793/1000000)⟩⟩]
def state14 : List Endpoint := [⟨689, true, (160793/1000000)⟩, ⟨469, true, (177921/1000000)⟩, ⟨236, true, (118883/1000000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨789, true, (107861/500000)⟩, ⟨479, true, (134847/1000000)⟩, ⟨367, true, (52903/500000)⟩, ⟨78, false, (105233/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 73, 84, 87, 22, 26, 38], ⟨67, true, (16633/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [62, 74, 85, 88, 84, 6, 5], ⟨679, true, (116189/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [62, 70, 85, 33, 89, 13, 3], ⟨467, true, (157921/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [63, 71, 86, 34, 89, 13, 35], ⟨478, true, (215021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [46, 1, 10, 85, 56, 22, 97], ⟨16, true, (43969/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [61, 5, 83, 84, 13, 41, 19], ⟨126, true, (164871/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [61, 75, 2, 80, 88, 18], ⟨137, true, (125529/1000000)⟩⟩, ⟨.polynomial 44, [33, 98, 12], ⟨49, true, (182597/500000)⟩⟩]
def state15 : List Endpoint := [⟨49, true, (182597/500000)⟩, ⟨137, true, (125529/1000000)⟩, ⟨126, true, (164871/500000)⟩, ⟨16, true, (43969/250000)⟩, ⟨478, true, (215021/1000000)⟩, ⟨467, true, (157921/1000000)⟩, ⟨679, true, (116189/1000000)⟩, ⟨67, true, (16633/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨49, true, (182597/500000)⟩, ⟨137, true, (125529/1000000)⟩, ⟨126, true, (164871/500000)⟩, ⟨16, true, (43969/250000)⟩, ⟨478, true, (215021/1000000)⟩, ⟨467, true, (157921/1000000)⟩, ⟨679, true, (116189/1000000)⟩, ⟨67, true, (16633/100000)⟩, ⟨689, true, (160793/1000000)⟩, ⟨469, true, (177921/1000000)⟩, ⟨236, true, (118883/1000000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨789, true, (107861/500000)⟩, ⟨367, true, (52903/500000)⟩, ⟨78, false, (105233/200000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (138259/1000000)⟩, ⟨129, true, (156657/500000)⟩, ⟨48, true, (314927/1000000)⟩, ⟨29, true, (86299/250000)⟩, ⟨379, true, (7343/50000)⟩, ⟨269, true, (209337/1000000)⟩, ⟨149, true, (120759/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨457, true, (61577/500000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 22, 25, 27, 28, 29, 38, 50, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [66, 63, 11], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 46, [4, 65, 45], ⟨18, true, (90469/250000)⟩⟩, ⟨.polynomial 47, [9, 66, 43], ⟨78, true, (35233/100000)⟩⟩, ⟨.polynomial 48, [13, 62, 57], ⟨234, true, (304883/1000000)⟩⟩, ⟨.polynomial 49, [6, 61, 48], ⟨128, true, (257871/500000)⟩⟩, ⟨.polynomial 65, [62, 26, 13], ⟨289, true, (46313/100000)⟩⟩, ⟨.polynomial 52, [7, 26, 48], ⟨139, true, (365389/1000000)⟩⟩, ⟨.polynomial 53, [20, 59, 48], ⟨378, true, (145903/500000)⟩⟩]
def state16 : List Endpoint := [⟨378, true, (145903/500000)⟩, ⟨139, true, (365389/1000000)⟩, ⟨289, true, (46313/100000)⟩, ⟨128, true, (257871/500000)⟩, ⟨234, true, (304883/1000000)⟩, ⟨78, true, (35233/100000)⟩, ⟨18, true, (90469/250000)⟩, ⟨59, true, (304809/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [55, 13, 53], ⟨146, true, (343921/1000000)⟩⟩, ⟨.polynomial 55, [56, 13, 52], ⟨148, true, (401021/1000000)⟩⟩, ⟨.polynomial 56, [55, 52, 16], ⟨169, true, (302189/1000000)⟩⟩, ⟨.polynomial 57, [54, 53, 23], ⟨189, true, (200861/500000)⟩⟩, ⟨.polynomial 3, [80, 74, 31, 28, 51], ⟨28, true, (134697/1000000)⟩⟩, ⟨.polynomial 58, [62, 35, 61, 3, 39], ⟨489, true, (7929/50000)⟩⟩, ⟨.polynomial 6, [74, 57, 9, 61, 43], ⟨127, true, (129899/1000000)⟩⟩, ⟨.polynomial 7, [70, 61, 8, 65, 46], ⟨149, true, (125123/1000000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (125123/1000000)⟩, ⟨127, true, (129899/1000000)⟩, ⟨489, true, (7929/50000)⟩, ⟨28, true, (134697/1000000)⟩, ⟨189, true, (200861/500000)⟩, ⟨169, true, (302189/1000000)⟩, ⟨148, true, (401021/1000000)⟩, ⟨146, true, (343921/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 66, [34, 57, 80, 20, 30], ⟨468, true, (23417/250000)⟩⟩, ⟨.polynomial 11, [17, 73, 80, 75, 57], ⟨479, true, (135869/1000000)⟩⟩, ⟨.polynomial 17, [9, 74, 63, 76, 65, 39, 52], ⟨467, true, (81647/500000)⟩⟩, ⟨.polynomial 18, [66, 13, 62, 77, 9, 75, 53], ⟨478, true, (27347/125000)⟩⟩, ⟨.polynomial 19, [87, 21, 44, 47, 86, 75, 51], ⟨47, true, (13771/100000)⟩⟩, ⟨.polynomial 60, [8, 72, 83, 31, 40, 73, 54], ⟨36, true, (145049/1000000)⟩⟩, ⟨.polynomial 61, [17, 73, 10, 32, 39, 74, 55], ⟨136, true, (71227/500000)⟩⟩, ⟨.polynomial 20, [10, 32, 85, 82, 42, 6, 56], ⟨46, true, (34467/250000)⟩⟩]
def state18 : List Endpoint := [⟨46, true, (34467/250000)⟩, ⟨136, true, (71227/500000)⟩, ⟨36, true, (145049/1000000)⟩, ⟨47, true, (13771/100000)⟩, ⟨478, true, (27347/125000)⟩, ⟨467, true, (81647/500000)⟩, ⟨479, true, (135869/1000000)⟩, ⟨468, true, (23417/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 22, [80, 22, 87, 19, 43, 67, 52], ⟨27, true, (166769/1000000)⟩⟩, ⟨.polynomial 24, [21, 14, 85, 76, 40, 34, 57], ⟨269, true, (44657/200000)⟩⟩, ⟨.polynomial 25, [22, 68, 81, 82, 41, 8, 62], ⟨379, true, (30559/200000)⟩⟩, ⟨.polynomial 26, [2, 90, 83], ⟨29, true, (352769/1000000)⟩⟩, ⟨.polynomial 62, [7, 93, 75], ⟨14, true, (32371/100000)⟩⟩, ⟨.polynomial 63, [5, 93, 12], ⟨48, true, (40567/125000)⟩⟩, ⟨.polynomial 27, [9, 93, 12], ⟨49, true, (366579/1000000)⟩⟩, ⟨.polynomial 64, [56, 45, 74], ⟨18, false, (14969/20000)⟩⟩]
def state19 : List Endpoint := [⟨18, false, (14969/20000)⟩, ⟨49, true, (366579/1000000)⟩, ⟨48, true, (40567/125000)⟩, ⟨14, true, (32371/100000)⟩, ⟨29, true, (352769/1000000)⟩, ⟨379, true, (30559/200000)⟩, ⟨269, true, (44657/200000)⟩, ⟨27, true, (166769/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 67, [91, 89, 15], ⟨248, true, (69917/250000)⟩⟩, ⟨.polynomial 32, [18, 89, 75], ⟨129, true, (315899/1000000)⟩⟩, ⟨.polynomial 33, [91, 8, 42], ⟨289, true, (238539/500000)⟩⟩, ⟨.polynomial 35, [12, 87, 79], ⟨138, true, (164227/500000)⟩⟩, ⟨.polynomial 36, [83, 17, 81], ⟨146, true, (174647/500000)⟩⟩, ⟨.polynomial 37, [84, 17, 80], ⟨148, true, (50597/125000)⟩⟩, ⟨.polynomial 38, [30, 52], ⟨38, true, (141719/1000000)⟩⟩, ⟨.polynomial 40, [35], ⟨123, true, (304883/1000000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (304883/1000000)⟩, ⟨38, true, (141719/1000000)⟩, ⟨148, true, (50597/125000)⟩, ⟨146, true, (174647/500000)⟩, ⟨138, true, (164227/500000)⟩, ⟨289, true, (238539/500000)⟩, ⟨129, true, (315899/1000000)⟩, ⟨248, true, (69917/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨123, true, (304883/1000000)⟩, ⟨38, true, (141719/1000000)⟩, ⟨148, true, (50597/125000)⟩, ⟨146, true, (174647/500000)⟩, ⟨138, true, (164227/500000)⟩, ⟨289, true, (238539/500000)⟩, ⟨129, true, (315899/1000000)⟩, ⟨248, true, (69917/250000)⟩, ⟨18, false, (14969/20000)⟩, ⟨49, true, (366579/1000000)⟩, ⟨48, true, (40567/125000)⟩, ⟨14, true, (32371/100000)⟩, ⟨29, true, (352769/1000000)⟩, ⟨379, true, (30559/200000)⟩, ⟨269, true, (44657/200000)⟩, ⟨27, true, (166769/1000000)⟩, ⟨46, true, (34467/250000)⟩, ⟨36, true, (145049/1000000)⟩, ⟨47, true, (13771/100000)⟩, ⟨478, true, (27347/125000)⟩, ⟨467, true, (81647/500000)⟩, ⟨149, true, (125123/1000000)⟩, ⟨127, true, (129899/1000000)⟩, ⟨489, true, (7929/50000)⟩, ⟨28, true, (134697/1000000)⟩, ⟨128, true, (257871/500000)⟩, ⟨78, true, (35233/100000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨16, true, (43969/250000)⟩, ⟨67, true, (16633/100000)⟩, ⟨236, true, (118883/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨457, true, (61577/500000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 35, 37, 39, 43, 47, 50, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [48, 64, 71, 15, 24, 45], ⟨78, false, (523681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [49, 65, 72, 16, 18, 31, 60], ⟨367, true, (21513/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [50, 66, 73, 17, 11, 68], ⟨479, true, (2127/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [51, 67, 74, 18, 73, 8], ⟨789, true, (218877/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [50, 59, 77, 22, 31, 60, 58], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [13, 57, 77, 33, 81, 5, 74], ⟨236, true, (119327/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [5, 55, 78, 35, 16, 25], ⟨468, true, (48243/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [6, 56, 79, 36, 16, 4, 30], ⟨469, true, (23023/125000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (23023/125000)⟩, ⟨468, true, (48243/500000)⟩, ⟨236, true, (119327/1000000)⟩, ⟨579, true, (2979/25000)⟩, ⟨789, true, (218877/1000000)⟩, ⟨479, true, (2127/15625)⟩, ⟨367, true, (21513/200000)⟩, ⟨78, false, (523681/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [7, 57, 80, 37, 78, 4], ⟨689, true, (40529/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [52, 2, 74, 76, 24, 27, 35], ⟨67, true, (861/5000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [53, 3, 75, 77, 22, 19, 80], ⟨69, true, (201399/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [54, 4, 76, 78, 75, 8, 7], ⟨679, true, (58407/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [54, 62, 76, 34, 19, 14, 35], ⟨478, true, (1793/8000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [44, 33, 11, 75, 48, 24, 86], ⟨16, true, (89051/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [52, 5, 73, 74, 14, 39, 20], ⟨126, true, (335059/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [52, 66, 2, 70, 78, 19], ⟨137, true, (126281/1000000)⟩⟩]
def state22 : List Endpoint := [⟨137, true, (126281/1000000)⟩, ⟨126, true, (335059/1000000)⟩, ⟨16, true, (89051/500000)⟩, ⟨478, true, (1793/8000)⟩, ⟨679, true, (58407/500000)⟩, ⟨69, true, (201399/500000)⟩, ⟨67, true, (861/5000)⟩, ⟨689, true, (40529/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 68, [32, 88, 9], ⟨48, true, (163677/500000)⟩⟩, ⟨.polynomial 44, [35, 88, 14], ⟨49, true, (183419/500000)⟩⟩, ⟨.polynomial 45, [92, 89, 13], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 46, [5, 91, 71], ⟨18, true, (182051/500000)⟩⟩, ⟨.polynomial 47, [10, 92, 69], ⟨78, true, (1791/5000)⟩⟩, ⟨.polynomial 48, [15, 88, 83], ⟨234, true, (305327/1000000)⟩⟩, ⟨.polynomial 49, [7, 87, 74], ⟨128, true, (521059/1000000)⟩⟩, ⟨.polynomial 52, [7, 36, 73], ⟨139, true, (93019/250000)⟩⟩]
def state23 : List Endpoint := [⟨139, true, (93019/250000)⟩, ⟨128, true, (521059/1000000)⟩, ⟨234, true, (305327/1000000)⟩, ⟨78, true, (1791/5000)⟩, ⟨18, true, (182051/500000)⟩, ⟨59, true, (7629/25000)⟩, ⟨49, true, (183419/500000)⟩, ⟨48, true, (163677/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 53, [22, 84, 73], ⟨378, true, (58713/200000)⟩⟩, ⟨.polynomial 55, [80, 12, 76], ⟨148, true, (3281/8000)⟩⟩, ⟨.polynomial 56, [79, 76, 14], ⟨169, true, (151407/500000)⟩⟩, ⟨.polynomial 57, [78, 77, 23], ⟨189, true, (404877/1000000)⟩⟩, ⟨.polynomial 3, [104, 98, 40, 29, 75], ⟨28, true, (137417/1000000)⟩⟩, ⟨.polynomial 58, [86, 50, 85, 3, 63], ⟨489, true, (162673/1000000)⟩⟩, ⟨.polynomial 6, [98, 81, 7, 85, 67], ⟨127, true, (32639/250000)⟩⟩, ⟨.polynomial 7, [94, 85, 7, 89, 70], ⟨149, true, (25213/200000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (25213/200000)⟩, ⟨127, true, (32639/250000)⟩, ⟨489, true, (162673/1000000)⟩, ⟨28, true, (137417/1000000)⟩, ⟨189, true, (404877/1000000)⟩, ⟨169, true, (151407/500000)⟩, ⟨148, true, (3281/8000)⟩, ⟨378, true, (58713/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨149, true, (25213/200000)⟩, ⟨127, true, (32639/250000)⟩, ⟨489, true, (162673/1000000)⟩, ⟨28, true, (137417/1000000)⟩, ⟨189, true, (404877/1000000)⟩, ⟨169, true, (151407/500000)⟩, ⟨148, true, (3281/8000)⟩, ⟨378, true, (58713/200000)⟩, ⟨128, true, (521059/1000000)⟩, ⟨234, true, (305327/1000000)⟩, ⟨78, true, (1791/5000)⟩, ⟨18, true, (182051/500000)⟩, ⟨59, true, (7629/25000)⟩, ⟨49, true, (183419/500000)⟩, ⟨48, true, (163677/500000)⟩, ⟨137, true, (126281/1000000)⟩, ⟨16, true, (89051/500000)⟩, ⟨478, true, (1793/8000)⟩, ⟨69, true, (201399/500000)⟩, ⟨67, true, (861/5000)⟩, ⟨689, true, (40529/250000)⟩, ⟨469, true, (23023/125000)⟩, ⟨236, true, (119327/1000000)⟩, ⟨78, false, (523681/1000000)⟩, ⟨123, true, (304883/1000000)⟩, ⟨146, true, (174647/500000)⟩, ⟨129, true, (315899/1000000)⟩, ⟨29, true, (352769/1000000)⟩, ⟨269, true, (44657/200000)⟩, ⟨347, false, (1297/2000)⟩, ⟨457, true, (61577/500000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 26, 31, 32, 35, 38, 44, 46, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 66, [14, 47, 70, 17, 23], ⟨468, true, (6121/62500)⟩⟩, ⟨.polynomial 11, [14, 63, 70, 65, 47], ⟨479, true, (8511/62500)⟩⟩, ⟨.polynomial 17, [27, 64, 53, 66, 55, 30, 42], ⟨467, true, (83371/500000)⟩⟩, ⟨.polynomial 19, [76, 18, 33, 36, 75, 64, 40], ⟨47, true, (137859/1000000)⟩⟩, ⟨.polynomial 60, [7, 61, 72, 26, 31, 62, 43], ⟨36, true, (36623/250000)⟩⟩, ⟨.polynomial 61, [13, 62, 9, 27, 31, 63, 44], ⟨136, true, (5757/40000)⟩⟩, ⟨.polynomial 20, [9, 27, 74, 71, 33, 5, 45], ⟨46, true, (14193/100000)⟩⟩, ⟨.polynomial 22, [69, 18, 76, 15, 34, 56, 41], ⟨27, true, (168831/1000000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (168831/1000000)⟩, ⟨46, true, (14193/100000)⟩, ⟨136, true, (5757/40000)⟩, ⟨36, true, (36623/250000)⟩, ⟨47, true, (137859/1000000)⟩, ⟨467, true, (83371/500000)⟩, ⟨479, true, (8511/62500)⟩, ⟨468, true, (6121/62500)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [17, 13, 74, 65, 32, 29, 46], ⟨269, true, (9057/40000)⟩⟩, ⟨.polynomial 25, [18, 57, 70, 71, 33, 7, 51], ⟨379, true, (153401/1000000)⟩⟩, ⟨.polynomial 26, [2, 79, 72], ⟨29, true, (354831/1000000)⟩⟩, ⟨.polynomial 62, [7, 82, 64], ⟨14, true, (323859/1000000)⟩⟩, ⟨.polynomial 63, [5, 82, 11], ⟨48, true, (166433/500000)⟩⟩, ⟨.polynomial 27, [9, 82, 11], ⟨49, true, (73407/200000)⟩⟩, ⟨.polynomial 64, [45, 37, 63], ⟨18, false, (372983/500000)⟩⟩, ⟨.polynomial 67, [80, 78, 14], ⟨248, true, (8873/31250)⟩⟩]
def state26 : List Endpoint := [⟨248, true, (8873/31250)⟩, ⟨18, false, (372983/500000)⟩, ⟨49, true, (73407/200000)⟩, ⟨48, true, (166433/500000)⟩, ⟨14, true, (323859/1000000)⟩, ⟨29, true, (354831/1000000)⟩, ⟨379, true, (153401/1000000)⟩, ⟨269, true, (9057/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 32, [17, 78, 64], ⟨129, true, (79139/250000)⟩⟩, ⟨.polynomial 33, [80, 8, 37], ⟨289, true, (481541/1000000)⟩⟩, ⟨.polynomial 35, [12, 76, 68], ⟨138, true, (13197/40000)⟩⟩, ⟨.polynomial 36, [72, 16, 70], ⟨146, true, (176371/500000)⟩⟩, ⟨.polynomial 38, [27, 43], ⟨38, true, (71643/500000)⟩⟩, ⟨.polynomial 40, [30], ⟨123, true, (305327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [68, 84, 91, 14, 25, 65], ⟨78, false, (130793/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [69, 85, 92, 15, 18, 45, 80], ⟨367, true, (53959/500000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (53959/500000)⟩, ⟨78, false, (130793/250000)⟩, ⟨123, true, (305327/1000000)⟩, ⟨38, true, (71643/500000)⟩, ⟨146, true, (176371/500000)⟩, ⟨138, true, (13197/40000)⟩, ⟨289, true, (481541/1000000)⟩, ⟨129, true, (79139/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [70, 86, 93, 16, 10, 88], ⟨479, true, (136213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [71, 87, 94, 17, 43, 16], ⟨679, true, (117603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [72, 88, 95, 18, 94, 8], ⟨789, true, (3433/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [71, 80, 98, 23, 39, 81, 79], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [13, 78, 98, 44, 102, 6, 95], ⟨236, true, (11947/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [6, 76, 99, 48, 16, 46], ⟨468, true, (99011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [7, 77, 100, 49, 16, 5, 32], ⟨469, true, (185953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [8, 78, 101, 50, 99, 4], ⟨689, true, (162423/1000000)⟩⟩]
def state28 : List Endpoint := [⟨689, true, (162423/1000000)⟩, ⟨469, true, (185953/1000000)⟩, ⟨468, true, (99011/1000000)⟩, ⟨236, true, (11947/100000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨789, true, (3433/15625)⟩, ⟨679, true, (117603/1000000)⟩, ⟨479, true, (136213/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [73, 2, 95, 97, 24, 28, 42], ⟨67, true, (173553/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [74, 3, 96, 98, 22, 19, 101], ⟨69, true, (404343/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [74, 82, 96, 35, 18, 40, 36], ⟨478, true, (114237/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [64, 32, 11, 95, 68, 23, 106], ⟨16, true, (179241/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [72, 4, 93, 94, 14, 44, 19], ⟨126, true, (67239/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [72, 86, 2, 90, 98, 18], ⟨137, true, (63231/500000)⟩⟩, ⟨.polynomial 68, [31, 108, 8], ⟨48, true, (333941/1000000)⟩⟩, ⟨.polynomial 44, [35, 108, 14], ⟨49, true, (11471/31250)⟩⟩]
def state29 : List Endpoint := [⟨49, true, (11471/31250)⟩, ⟨48, true, (333941/1000000)⟩, ⟨137, true, (63231/500000)⟩, ⟨126, true, (67239/200000)⟩, ⟨16, true, (179241/1000000)⟩, ⟨478, true, (114237/500000)⟩, ⟨69, true, (404343/1000000)⟩, ⟨67, true, (173553/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨49, true, (11471/31250)⟩, ⟨48, true, (333941/1000000)⟩, ⟨137, true, (63231/500000)⟩, ⟨126, true, (67239/200000)⟩, ⟨16, true, (179241/1000000)⟩, ⟨478, true, (114237/500000)⟩, ⟨69, true, (404343/1000000)⟩, ⟨67, true, (173553/1000000)⟩, ⟨689, true, (162423/1000000)⟩, ⟨469, true, (185953/1000000)⟩, ⟨236, true, (11947/100000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨789, true, (3433/15625)⟩, ⟨679, true, (117603/1000000)⟩, ⟨367, true, (53959/500000)⟩, ⟨78, false, (130793/250000)⟩, ⟨123, true, (305327/1000000)⟩, ⟨38, true, (71643/500000)⟩, ⟨146, true, (176371/500000)⟩, ⟨129, true, (79139/250000)⟩, ⟨29, true, (354831/1000000)⟩, ⟨379, true, (153401/1000000)⟩, ⟨269, true, (9057/40000)⟩, ⟨149, true, (25213/200000)⟩, ⟨347, false, (1297/2000)⟩, ⟨457, true, (61577/500000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 23, 29, 30, 31, 40, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [67, 64, 11], ⟨59, true, (305203/1000000)⟩⟩, ⟨.polynomial 46, [5, 66, 46], ⟨18, true, (365241/1000000)⟩⟩, ⟨.polynomial 47, [9, 67, 44], ⟨78, true, (359553/1000000)⟩⟩, ⟨.polynomial 48, [13, 63, 58], ⟨234, true, (30547/100000)⟩⟩, ⟨.polynomial 49, [7, 62, 49], ⟨128, true, (104439/200000)⟩⟩, ⟨.polynomial 52, [7, 26, 48], ⟨139, true, (372863/1000000)⟩⟩, ⟨.polynomial 53, [20, 59, 48], ⟨378, true, (146959/500000)⟩⟩, ⟨.polynomial 55, [55, 12, 51], ⟨148, true, (207237/500000)⟩⟩]
def state30 : List Endpoint := [⟨148, true, (207237/500000)⟩, ⟨378, true, (146959/500000)⟩, ⟨139, true, (372863/1000000)⟩, ⟨128, true, (104439/200000)⟩, ⟨234, true, (30547/100000)⟩, ⟨78, true, (359553/1000000)⟩, ⟨18, true, (365241/1000000)⟩, ⟨59, true, (305203/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 56, [54, 51, 21], ⟨169, true, (303603/1000000)⟩⟩, ⟨.polynomial 57, [53, 52, 21], ⟨189, true, (25357/62500)⟩⟩, ⟨.polynomial 3, [79, 73, 30, 27, 50], ⟨28, true, (27687/200000)⟩⟩, ⟨.polynomial 58, [61, 34, 60, 3, 38], ⟨489, true, (164281/1000000)⟩⟩, ⟨.polynomial 6, [73, 56, 7, 60, 42], ⟨127, true, (16337/125000)⟩⟩, ⟨.polynomial 7, [69, 60, 7, 64, 45], ⟨149, true, (3943/31250)⟩⟩, ⟨.polynomial 66, [15, 56, 79, 19, 29], ⟨468, true, (3999/40000)⟩⟩, ⟨.polynomial 11, [15, 72, 79, 74, 56], ⟨479, true, (6811/50000)⟩⟩]
def state31 : List Endpoint := [⟨479, true, (6811/50000)⟩, ⟨468, true, (3999/40000)⟩, ⟨149, true, (3943/31250)⟩, ⟨127, true, (16337/125000)⟩, ⟨489, true, (164281/1000000)⟩, ⟨28, true, (27687/200000)⟩, ⟨189, true, (25357/62500)⟩, ⟨169, true, (303603/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 17, [34, 73, 62, 75, 64, 38, 51], ⟨467, true, (83959/500000)⟩⟩, ⟨.polynomial 19, [85, 19, 42, 45, 84, 73, 49], ⟨47, true, (27579/200000)⟩⟩, ⟨.polynomial 60, [7, 70, 81, 28, 38, 71, 52], ⟨36, true, (146933/1000000)⟩⟩, ⟨.polynomial 61, [14, 71, 9, 29, 38, 72, 53], ⟨136, true, (28859/200000)⟩⟩, ⟨.polynomial 20, [9, 29, 83, 80, 40, 5, 54], ⟨46, true, (143479/1000000)⟩⟩, ⟨.polynomial 22, [78, 19, 85, 16, 41, 65, 50], ⟨27, true, (84711/500000)⟩⟩, ⟨.polynomial 24, [18, 13, 83, 74, 38, 31, 55], ⟨269, true, (227459/1000000)⟩⟩, ⟨.polynomial 25, [19, 66, 79, 80, 39, 7, 60], ⟨379, true, (307/2000)⟩⟩]
def state32 : List Endpoint := [⟨379, true, (307/2000)⟩, ⟨269, true, (227459/1000000)⟩, ⟨27, true, (84711/500000)⟩, ⟨46, true, (143479/1000000)⟩, ⟨136, true, (28859/200000)⟩, ⟨36, true, (146933/1000000)⟩, ⟨47, true, (27579/200000)⟩, ⟨467, true, (83959/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 26, [2, 88, 81], ⟨29, true, (177711/500000)⟩⟩, ⟨.polynomial 62, [7, 91, 73], ⟨14, true, (64779/200000)⟩⟩, ⟨.polynomial 63, [5, 91, 11], ⟨48, true, (168227/500000)⟩⟩, ⟨.polynomial 27, [9, 91, 11], ⟨49, true, (73423/200000)⟩⟩, ⟨.polynomial 64, [54, 43, 72], ⟨18, false, (745457/1000000)⟩⟩, ⟨.polynomial 67, [89, 87, 14], ⟨248, true, (11439/40000)⟩⟩, ⟨.polynomial 32, [17, 87, 73], ⟨129, true, (39587/125000)⟩⟩, ⟨.polynomial 33, [89, 8, 39], ⟨289, true, (241441/500000)⟩⟩]
def state33 : List Endpoint := [⟨289, true, (241441/500000)⟩, ⟨129, true, (39587/125000)⟩, ⟨248, true, (11439/40000)⟩, ⟨18, false, (745457/1000000)⟩, ⟨49, true, (73423/200000)⟩, ⟨48, true, (168227/500000)⟩, ⟨14, true, (64779/200000)⟩, ⟨29, true, (177711/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [12, 85, 77], ⟨138, true, (66059/200000)⟩⟩, ⟨.polynomial 36, [81, 16, 79], ⟨146, true, (176959/500000)⟩⟩, ⟨.polynomial 38, [27, 49], ⟨38, true, (28721/200000)⟩⟩, ⟨.polynomial 40, [31], ⟨123, true, (30547/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [77, 93, 100, 14, 25, 74], ⟨78, false, (261491/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [78, 94, 101, 15, 18, 47, 89], ⟨367, true, (108027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [79, 95, 102, 16, 10, 97], ⟨479, true, (34057/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [80, 96, 103, 17, 45, 16], ⟨679, true, (23617/200000)⟩⟩]
def state34 : List Endpoint := [⟨679, true, (23617/200000)⟩, ⟨479, true, (34057/250000)⟩, ⟨367, true, (108027/1000000)⟩, ⟨78, false, (261491/500000)⟩, ⟨123, true, (30547/100000)⟩, ⟨38, true, (28721/200000)⟩, ⟨146, true, (176959/500000)⟩, ⟨138, true, (66059/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨679, true, (23617/200000)⟩, ⟨479, true, (34057/250000)⟩, ⟨367, true, (108027/1000000)⟩, ⟨78, false, (261491/500000)⟩, ⟨123, true, (30547/100000)⟩, ⟨38, true, (28721/200000)⟩, ⟨146, true, (176959/500000)⟩, ⟨138, true, (66059/200000)⟩, ⟨289, true, (241441/500000)⟩, ⟨129, true, (39587/125000)⟩, ⟨248, true, (11439/40000)⟩, ⟨18, false, (745457/1000000)⟩, ⟨49, true, (73423/200000)⟩, ⟨48, true, (168227/500000)⟩, ⟨14, true, (64779/200000)⟩, ⟨29, true, (177711/500000)⟩, ⟨379, true, (307/2000)⟩, ⟨269, true, (227459/1000000)⟩, ⟨27, true, (84711/500000)⟩, ⟨46, true, (143479/1000000)⟩, ⟨47, true, (27579/200000)⟩, ⟨467, true, (83959/500000)⟩, ⟨149, true, (3943/31250)⟩, ⟨127, true, (16337/125000)⟩, ⟨489, true, (164281/1000000)⟩, ⟨148, true, (207237/500000)⟩, ⟨128, true, (104439/200000)⟩, ⟨78, true, (359553/1000000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨16, true, (179241/1000000)⟩, ⟨478, true, (114237/500000)⟩, ⟨67, true, (173553/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨457, true, (61577/500000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 28, 32, 35, 37, 39, 44, 45, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [49, 65, 72, 18, 71, 8], ⟨789, true, (109981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [48, 57, 75, 21, 29, 58, 56], ⟨579, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [13, 55, 75, 31, 79, 6, 72], ⟨236, true, (59753/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [6, 53, 76, 34, 16, 33], ⟨468, true, (100459/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [7, 54, 77, 35, 16, 5, 28], ⟨469, true, (37319/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [8, 55, 78, 36, 76, 4], ⟨689, true, (81263/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 2, 72, 74, 24, 26, 33], ⟨67, true, (173927/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [51, 3, 73, 75, 22, 19, 78], ⟨69, true, (404779/1000000)⟩⟩]
def state35 : List Endpoint := [⟨69, true, (404779/1000000)⟩, ⟨67, true, (173927/1000000)⟩, ⟨689, true, (81263/500000)⟩, ⟨469, true, (37319/200000)⟩, ⟨468, true, (100459/1000000)⟩, ⟨236, true, (59753/500000)⟩, ⟨579, true, (14901/125000)⟩, ⟨789, true, (109981/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [51, 59, 73, 31, 18, 33, 32], ⟨478, true, (28831/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [41, 30, 11, 72, 45, 23, 83], ⟨16, true, (179623/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [49, 4, 70, 71, 14, 36, 19], ⟨126, true, (42059/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [49, 63, 2, 67, 75, 18], ⟨137, true, (31627/250000)⟩⟩, ⟨.polynomial 68, [31, 85, 8], ⟨48, true, (168469/500000)⟩⟩, ⟨.polynomial 44, [33, 85, 14], ⟨49, true, (367123/1000000)⟩⟩, ⟨.polynomial 45, [89, 86, 12], ⟨59, true, (38151/125000)⟩⟩, ⟨.polynomial 46, [5, 88, 68], ⟨18, true, (365623/1000000)⟩⟩]
def state36 : List Endpoint := [⟨18, true, (365623/1000000)⟩, ⟨59, true, (38151/125000)⟩, ⟨49, true, (367123/1000000)⟩, ⟨48, true, (168469/500000)⟩, ⟨137, true, (31627/250000)⟩, ⟨126, true, (42059/125000)⟩, ⟨16, true, (179623/1000000)⟩, ⟨478, true, (28831/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [9, 89, 66], ⟨78, true, (359927/1000000)⟩⟩, ⟨.polynomial 48, [14, 85, 80], ⟨234, true, (152753/500000)⟩⟩, ⟨.polynomial 49, [7, 84, 71], ⟨128, true, (65309/125000)⟩⟩, ⟨.polynomial 52, [7, 35, 70], ⟨139, true, (23313/62500)⟩⟩, ⟨.polynomial 53, [22, 81, 70], ⟨378, true, (294027/1000000)⟩⟩, ⟨.polynomial 55, [77, 12, 73], ⟨148, true, (52081/125000)⟩⟩, ⟨.polynomial 56, [76, 73, 22], ⟨169, true, (60817/200000)⟩⟩, ⟨.polynomial 57, [75, 74, 22], ⟨189, true, (202981/500000)⟩⟩]
def state37 : List Endpoint := [⟨189, true, (202981/500000)⟩, ⟨169, true, (60817/200000)⟩, ⟨148, true, (52081/125000)⟩, ⟨378, true, (294027/1000000)⟩, ⟨139, true, (23313/62500)⟩, ⟨128, true, (65309/125000)⟩, ⟨234, true, (152753/500000)⟩, ⟨78, true, (359927/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 3, [101, 95, 39, 29, 72], ⟨28, true, (138673/1000000)⟩⟩, ⟨.polynomial 58, [83, 47, 82, 3, 60], ⟨489, true, (6599/40000)⟩⟩, ⟨.polynomial 6, [95, 78, 7, 82, 64], ⟨127, true, (13073/100000)⟩⟩, ⟨.polynomial 7, [91, 82, 7, 86, 67], ⟨149, true, (31549/250000)⟩⟩, ⟨.polynomial 66, [15, 78, 101, 19, 31], ⟨468, true, (100931/1000000)⟩⟩, ⟨.polynomial 11, [15, 94, 101, 96, 78], ⟨479, true, (136229/1000000)⟩⟩, ⟨.polynomial 17, [36, 95, 84, 97, 86, 47, 73], ⟨467, true, (21039/125000)⟩⟩, ⟨.polynomial 19, [107, 19, 64, 67, 106, 95, 71], ⟨47, true, (8619/62500)⟩⟩]
def state38 : List Endpoint := [⟨47, true, (8619/62500)⟩, ⟨467, true, (21039/125000)⟩, ⟨479, true, (136229/1000000)⟩, ⟨468, true, (100931/1000000)⟩, ⟨149, true, (31549/250000)⟩, ⟨127, true, (13073/100000)⟩, ⟨489, true, (6599/40000)⟩, ⟨28, true, (138673/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨47, true, (8619/62500)⟩, ⟨467, true, (21039/125000)⟩, ⟨479, true, (136229/1000000)⟩, ⟨468, true, (100931/1000000)⟩, ⟨149, true, (31549/250000)⟩, ⟨127, true, (13073/100000)⟩, ⟨489, true, (6599/40000)⟩, ⟨28, true, (138673/1000000)⟩, ⟨189, true, (202981/500000)⟩, ⟨169, true, (60817/200000)⟩, ⟨148, true, (52081/125000)⟩, ⟨378, true, (294027/1000000)⟩, ⟨128, true, (65309/125000)⟩, ⟨234, true, (152753/500000)⟩, ⟨78, true, (359927/1000000)⟩, ⟨18, true, (365623/1000000)⟩, ⟨59, true, (38151/125000)⟩, ⟨16, true, (179623/1000000)⟩, ⟨478, true, (28831/125000)⟩, ⟨69, true, (404779/1000000)⟩, ⟨67, true, (173927/1000000)⟩, ⟨689, true, (81263/500000)⟩, ⟨469, true, (37319/200000)⟩, ⟨236, true, (59753/500000)⟩, ⟨78, false, (261491/500000)⟩, ⟨123, true, (30547/100000)⟩, ⟨129, true, (39587/125000)⟩, ⟨29, true, (177711/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨457, true, (61577/500000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27, 29, 35, 36, 41, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 60, [7, 56, 67, 23, 27, 57, 38], ⟨36, true, (147049/1000000)⟩⟩, ⟨.polynomial 61, [13, 57, 9, 24, 27, 58, 39], ⟨136, true, (14439/100000)⟩⟩, ⟨.polynomial 20, [9, 24, 69, 66, 29, 5, 40], ⟨46, true, (72043/500000)⟩⟩, ⟨.polynomial 22, [64, 18, 71, 15, 30, 51, 36], ⟨27, true, (169593/1000000)⟩⟩, ⟨.polynomial 24, [17, 13, 69, 60, 29, 26, 41], ⟨269, true, (113947/500000)⟩⟩, ⟨.polynomial 25, [18, 52, 65, 66, 30, 7, 46], ⟨379, true, (153529/1000000)⟩⟩, ⟨.polynomial 26, [2, 74, 67], ⟨29, true, (355593/1000000)⟩⟩, ⟨.polynomial 62, [7, 77, 59], ⟨14, true, (5061/15625)⟩⟩]
def state39 : List Endpoint := [⟨14, true, (5061/15625)⟩, ⟨29, true, (355593/1000000)⟩, ⟨379, true, (153529/1000000)⟩, ⟨269, true, (113947/500000)⟩, ⟨27, true, (169593/1000000)⟩, ⟨46, true, (72043/500000)⟩, ⟨136, true, (14439/100000)⟩, ⟨36, true, (147049/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 63, [5, 77, 11], ⟨48, true, (338017/1000000)⟩⟩, ⟨.polynomial 27, [9, 77, 11], ⟨49, true, (367133/1000000)⟩⟩, ⟨.polynomial 64, [40, 34, 58], ⟨18, false, (745267/1000000)⟩⟩, ⟨.polynomial 67, [75, 73, 14], ⟨248, true, (286931/1000000)⟩⟩, ⟨.polynomial 32, [17, 73, 59], ⟨129, true, (31673/100000)⟩⟩, ⟨.polynomial 33, [75, 8, 34], ⟨289, true, (24171/50000)⟩⟩, ⟨.polynomial 35, [12, 71, 63], ⟨138, true, (33039/100000)⟩⟩, ⟨.polynomial 36, [67, 16, 65], ⟨146, true, (44289/125000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (44289/125000)⟩, ⟨138, true, (33039/100000)⟩, ⟨289, true, (24171/50000)⟩, ⟨129, true, (31673/100000)⟩, ⟨248, true, (286931/1000000)⟩, ⟨18, false, (745267/1000000)⟩, ⟨49, true, (367133/1000000)⟩, ⟨48, true, (338017/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [27, 40], ⟨38, true, (143713/1000000)⟩⟩, ⟨.polynomial 40, [30], ⟨123, true, (152753/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [63, 79, 86, 14, 25, 60], ⟨78, false, (261469/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [64, 80, 87, 15, 18, 42, 75], ⟨367, true, (21611/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [65, 81, 88, 16, 10, 83], ⟨479, true, (136231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [66, 82, 89, 17, 40, 16], ⟨679, true, (14781/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [67, 83, 90, 18, 89, 8], ⟨789, true, (220063/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 75, 93, 23, 39, 76, 74], ⟨579, true, (119209/1000000)⟩⟩]
def state41 : List Endpoint := [⟨579, true, (119209/1000000)⟩, ⟨789, true, (220063/1000000)⟩, ⟨679, true, (14781/125000)⟩, ⟨479, true, (136231/1000000)⟩, ⟨367, true, (21611/200000)⟩, ⟨78, false, (261469/500000)⟩, ⟨123, true, (152753/500000)⟩, ⟨38, true, (143713/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [13, 73, 93, 41, 97, 6, 90], ⟨236, true, (59759/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [6, 71, 94, 45, 16, 43], ⟨468, true, (25283/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [7, 72, 95, 46, 16, 5, 32], ⟨469, true, (37371/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [8, 73, 96, 47, 94, 4], ⟨689, true, (81279/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [68, 2, 90, 92, 24, 28, 42], ⟨67, true, (34809/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [69, 3, 91, 93, 22, 19, 96], ⟨69, true, (50613/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [69, 77, 91, 35, 18, 40, 36], ⟨478, true, (231653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [59, 32, 11, 90, 63, 23, 101], ⟨16, true, (44937/250000)⟩⟩]
def state42 : List Endpoint := [⟨16, true, (44937/250000)⟩, ⟨478, true, (231653/1000000)⟩, ⟨69, true, (50613/125000)⟩, ⟨67, true, (34809/200000)⟩, ⟨689, true, (81279/500000)⟩, ⟨469, true, (37371/200000)⟩, ⟨468, true, (25283/250000)⟩, ⟨236, true, (59759/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨16, true, (44937/250000)⟩, ⟨478, true, (231653/1000000)⟩, ⟨69, true, (50613/125000)⟩, ⟨67, true, (34809/200000)⟩, ⟨689, true, (81279/500000)⟩, ⟨469, true, (37371/200000)⟩, ⟨468, true, (25283/250000)⟩, ⟨236, true, (59759/500000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨789, true, (220063/1000000)⟩, ⟨679, true, (14781/125000)⟩, ⟨479, true, (136231/1000000)⟩, ⟨367, true, (21611/200000)⟩, ⟨78, false, (261469/500000)⟩, ⟨123, true, (152753/500000)⟩, ⟨38, true, (143713/1000000)⟩, ⟨146, true, (44289/125000)⟩, ⟨138, true, (33039/100000)⟩, ⟨129, true, (31673/100000)⟩, ⟨29, true, (355593/1000000)⟩, ⟨379, true, (153529/1000000)⟩, ⟨269, true, (113947/500000)⟩, ⟨46, true, (72043/500000)⟩, ⟨47, true, (8619/62500)⟩, ⟨149, true, (31549/250000)⟩, ⟨128, true, (65309/125000)⟩, ⟨347, false, (1297/2000)⟩, ⟨457, true, (61577/500000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 25, 26, 27, 29, 32, 36, 44, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [33, 4, 53, 54, 14, 25, 18], ⟨126, true, (336541/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [33, 46, 2, 50, 58, 18], ⟨137, true, (3163/25000)⟩⟩, ⟨.polynomial 68, [24, 68, 8], ⟨48, true, (169109/500000)⟩⟩, ⟨.polynomial 44, [26, 68, 14], ⟨49, true, (73427/200000)⟩⟩, ⟨.polynomial 45, [72, 69, 12], ⟨59, true, (305209/1000000)⟩⟩, ⟨.polynomial 46, [5, 71, 51], ⟨18, true, (91437/250000)⟩⟩, ⟨.polynomial 47, [9, 72, 49], ⟨78, true, (72009/200000)⟩⟩, ⟨.polynomial 48, [14, 68, 63], ⟨234, true, (152759/500000)⟩⟩]
def state43 : List Endpoint := [⟨234, true, (152759/500000)⟩, ⟨78, true, (72009/200000)⟩, ⟨18, true, (91437/250000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨49, true, (73427/200000)⟩, ⟨48, true, (169109/500000)⟩, ⟨137, true, (3163/25000)⟩, ⟨126, true, (336541/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 49, [7, 67, 54], ⟨128, true, (522541/1000000)⟩⟩, ⟨.polynomial 52, [7, 29, 53], ⟨139, true, (373049/1000000)⟩⟩, ⟨.polynomial 53, [22, 64, 53], ⟨378, true, (58811/200000)⟩⟩, ⟨.polynomial 55, [60, 12, 56], ⟨148, true, (417653/1000000)⟩⟩, ⟨.polynomial 56, [59, 56, 22], ⟨169, true, (38031/125000)⟩⟩, ⟨.polynomial 57, [58, 57, 22], ⟨189, true, (406063/1000000)⟩⟩, ⟨.polynomial 3, [84, 78, 33, 29, 55], ⟨28, true, (34687/250000)⟩⟩, ⟨.polynomial 58, [66, 39, 65, 3, 44], ⟨489, true, (165287/1000000)⟩⟩]
def state44 : List Endpoint := [⟨489, true, (165287/1000000)⟩, ⟨28, true, (34687/250000)⟩, ⟨189, true, (406063/1000000)⟩, ⟨169, true, (38031/125000)⟩, ⟨148, true, (417653/1000000)⟩, ⟨378, true, (58811/200000)⟩, ⟨139, true, (373049/1000000)⟩, ⟨128, true, (522541/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 6, [78, 61, 7, 65, 48], ⟨127, true, (130739/1000000)⟩⟩, ⟨.polynomial 7, [74, 65, 7, 69, 51], ⟨149, true, (63101/500000)⟩⟩, ⟨.polynomial 66, [15, 61, 84, 19, 31], ⟨468, true, (50673/500000)⟩⟩, ⟨.polynomial 11, [15, 77, 84, 79, 61], ⟨479, true, (17029/125000)⟩⟩, ⟨.polynomial 17, [36, 78, 67, 80, 69, 41, 57], ⟨467, true, (8423/50000)⟩⟩, ⟨.polynomial 19, [90, 19, 48, 51, 89, 78, 55], ⟨47, true, (137907/1000000)⟩⟩, ⟨.polynomial 60, [7, 75, 86, 29, 41, 76, 58], ⟨36, true, (29417/200000)⟩⟩, ⟨.polynomial 61, [14, 76, 9, 30, 41, 77, 59], ⟨136, true, (7221/50000)⟩⟩]
def state45 : List Endpoint := [⟨136, true, (7221/50000)⟩, ⟨36, true, (29417/200000)⟩, ⟨47, true, (137907/1000000)⟩, ⟨467, true, (8423/50000)⟩, ⟨479, true, (17029/125000)⟩, ⟨468, true, (50673/500000)⟩, ⟨149, true, (63101/500000)⟩, ⟨127, true, (130739/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 20, [9, 29, 88, 85, 43, 5, 60], ⟨46, true, (144331/1000000)⟩⟩, ⟨.polynomial 22, [83, 19, 90, 16, 44, 70, 56], ⟨27, true, (169643/1000000)⟩⟩, ⟨.polynomial 24, [18, 13, 88, 79, 40, 31, 61], ⟨269, true, (228053/1000000)⟩⟩, ⟨.polynomial 25, [19, 71, 84, 85, 41, 7, 66], ⟨379, true, (153537/1000000)⟩⟩, ⟨.polynomial 26, [2, 93, 86], ⟨29, true, (355643/1000000)⟩⟩, ⟨.polynomial 62, [7, 96, 78], ⟨14, true, (323907/1000000)⟩⟩, ⟨.polynomial 63, [5, 96, 11], ⟨48, true, (338677/1000000)⟩⟩, ⟨.polynomial 27, [9, 96, 11], ⟨49, true, (367139/1000000)⟩⟩]
def state46 : List Endpoint := [⟨49, true, (367139/1000000)⟩, ⟨48, true, (338677/1000000)⟩, ⟨14, true, (323907/1000000)⟩, ⟨29, true, (355643/1000000)⟩, ⟨379, true, (153537/1000000)⟩, ⟨269, true, (228053/1000000)⟩, ⟨27, true, (169643/1000000)⟩, ⟨46, true, (144331/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 64, [60, 45, 77], ⟨18, false, (745223/1000000)⟩⟩, ⟨.polynomial 67, [94, 92, 14], ⟨248, true, (143673/500000)⟩⟩, ⟨.polynomial 32, [17, 92, 78], ⟨129, true, (316739/1000000)⟩⟩, ⟨.polynomial 33, [94, 8, 39], ⟨289, true, (483611/1000000)⟩⟩, ⟨.polynomial 35, [12, 90, 82], ⟨138, true, (16521/50000)⟩⟩, ⟨.polynomial 36, [86, 16, 84], ⟨146, true, (17723/50000)⟩⟩, ⟨.polynomial 38, [27, 51], ⟨38, true, (143739/1000000)⟩⟩, ⟨.polynomial 40, [31], ⟨123, true, (152759/500000)⟩⟩]
def state47 : List Endpoint := [⟨123, true, (152759/500000)⟩, ⟨38, true, (143739/1000000)⟩, ⟨146, true, (17723/50000)⟩, ⟨138, true, (16521/50000)⟩, ⟨289, true, (483611/1000000)⟩, ⟨129, true, (316739/1000000)⟩, ⟨248, true, (143673/500000)⟩, ⟨18, false, (745223/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨123, true, (152759/500000)⟩, ⟨38, true, (143739/1000000)⟩, ⟨146, true, (17723/50000)⟩, ⟨138, true, (16521/50000)⟩, ⟨289, true, (483611/1000000)⟩, ⟨129, true, (316739/1000000)⟩, ⟨248, true, (143673/500000)⟩, ⟨18, false, (745223/1000000)⟩, ⟨49, true, (367139/1000000)⟩, ⟨48, true, (338677/1000000)⟩, ⟨14, true, (323907/1000000)⟩, ⟨29, true, (355643/1000000)⟩, ⟨379, true, (153537/1000000)⟩, ⟨269, true, (228053/1000000)⟩, ⟨27, true, (169643/1000000)⟩, ⟨46, true, (144331/1000000)⟩, ⟨36, true, (29417/200000)⟩, ⟨47, true, (137907/1000000)⟩, ⟨467, true, (8423/50000)⟩, ⟨479, true, (17029/125000)⟩, ⟨149, true, (63101/500000)⟩, ⟨127, true, (130739/1000000)⟩, ⟨489, true, (165287/1000000)⟩, ⟨28, true, (34687/250000)⟩, ⟨148, true, (417653/1000000)⟩, ⟨128, true, (522541/1000000)⟩, ⟨78, true, (72009/200000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨16, true, (44937/250000)⟩, ⟨478, true, (231653/1000000)⟩, ⟨69, true, (50613/125000)⟩, ⟨67, true, (34809/200000)⟩, ⟨236, true, (59759/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 28, 31, 33, 35, 40, 41, 42, 43, 47, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [47, 63, 70, 14, 23, 45], ⟨78, false, (130731/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [48, 64, 71, 15, 17, 33, 59], ⟨367, true, (3377/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [49, 65, 72, 16, 32, 15], ⟨679, true, (118301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [50, 66, 73, 17, 72, 7], ⟨789, true, (110049/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [11, 55, 75, 32, 77, 4, 72], ⟨236, true, (119521/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [4, 53, 76, 36, 14, 34], ⟨468, true, (10143/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [5, 54, 77, 37, 14, 25, 28], ⟨469, true, (23371/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 55, 78, 38, 76, 3], ⟨689, true, (20321/125000)⟩⟩]
def state48 : List Endpoint := [⟨689, true, (20321/125000)⟩, ⟨469, true, (23371/125000)⟩, ⟨468, true, (10143/100000)⟩, ⟨236, true, (119521/1000000)⟩, ⟨789, true, (110049/500000)⟩, ⟨679, true, (118301/1000000)⟩, ⟨367, true, (3377/31250)⟩, ⟨78, false, (130731/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [52, 2, 72, 74, 22, 25, 34], ⟨67, true, (87043/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [53, 3, 73, 75, 20, 17, 78], ⟨69, true, (404941/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [53, 59, 73, 31, 16, 34, 32], ⟨478, true, (232107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [44, 29, 9, 72, 47, 21, 83], ⟨16, true, (89897/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [51, 4, 70, 71, 12, 37, 17], ⟨126, true, (4207/12500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [51, 63, 2, 67, 75, 16], ⟨137, true, (31631/250000)⟩⟩, ⟨.polynomial 68, [29, 85, 8], ⟨48, true, (338761/1000000)⟩⟩, ⟨.polynomial 46, [3, 86, 66], ⟨18, true, (182897/500000)⟩⟩]
def state49 : List Endpoint := [⟨18, true, (182897/500000)⟩, ⟨48, true, (338761/1000000)⟩, ⟨137, true, (31631/250000)⟩, ⟨126, true, (4207/12500)⟩, ⟨16, true, (89897/500000)⟩, ⟨478, true, (232107/1000000)⟩, ⟨69, true, (404941/1000000)⟩, ⟨67, true, (87043/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 47, [7, 87, 64], ⟨78, true, (180043/500000)⟩⟩, ⟨.polynomial 48, [12, 83, 78], ⟨234, true, (305521/1000000)⟩⟩, ⟨.polynomial 49, [5, 82, 69], ⟨128, true, (1633/3125)⟩⟩, ⟨.polynomial 52, [5, 31, 68], ⟨139, true, (373061/1000000)⟩⟩, ⟨.polynomial 53, [18, 79, 68], ⟨378, true, (18379/62500)⟩⟩, ⟨.polynomial 55, [75, 10, 71], ⟨148, true, (418107/1000000)⟩⟩, ⟨.polynomial 56, [74, 71, 19], ⟨169, true, (304301/1000000)⟩⟩, ⟨.polynomial 3, [96, 92, 34, 24, 69], ⟨28, true, (8673/62500)⟩⟩]
def state50 : List Endpoint := [⟨28, true, (8673/62500)⟩, ⟨169, true, (304301/1000000)⟩, ⟨148, true, (418107/1000000)⟩, ⟨378, true, (18379/62500)⟩, ⟨139, true, (373061/1000000)⟩, ⟨128, true, (1633/3125)⟩, ⟨234, true, (305521/1000000)⟩, ⟨78, true, (180043/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 58, [80, 44, 79, 2, 59], ⟨489, true, (165427/1000000)⟩⟩, ⟨.polynomial 6, [92, 75, 6, 79, 63], ⟨127, true, (130741/1000000)⟩⟩, ⟨.polynomial 7, [88, 79, 6, 83, 66], ⟨149, true, (31551/250000)⟩⟩, ⟨.polynomial 66, [12, 75, 98, 16, 26], ⟨468, true, (50763/500000)⟩⟩, ⟨.polynomial 17, [30, 91, 80, 93, 82, 41, 71], ⟨467, true, (33703/200000)⟩⟩, ⟨.polynomial 60, [5, 87, 98, 24, 40, 88, 71], ⟨36, true, (73547/500000)⟩⟩, ⟨.polynomial 20, [6, 23, 99, 96, 41, 2, 72], ⟨46, true, (9027/62500)⟩⟩, ⟨.polynomial 22, [94, 15, 101, 12, 42, 81, 68], ⟨27, true, (84829/500000)⟩⟩]
def state51 : List Endpoint := [⟨27, true, (84829/500000)⟩, ⟨46, true, (9027/62500)⟩, ⟨36, true, (73547/500000)⟩, ⟨467, true, (33703/200000)⟩, ⟨468, true, (50763/500000)⟩, ⟨149, true, (31551/250000)⟩, ⟨127, true, (130741/1000000)⟩, ⟨489, true, (165427/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨27, true, (84829/500000)⟩, ⟨46, true, (9027/62500)⟩, ⟨36, true, (73547/500000)⟩, ⟨467, true, (33703/200000)⟩, ⟨468, true, (50763/500000)⟩, ⟨149, true, (31551/250000)⟩, ⟨127, true, (130741/1000000)⟩, ⟨489, true, (165427/1000000)⟩, ⟨28, true, (8673/62500)⟩, ⟨169, true, (304301/1000000)⟩, ⟨148, true, (418107/1000000)⟩, ⟨378, true, (18379/62500)⟩, ⟨128, true, (1633/3125)⟩, ⟨234, true, (305521/1000000)⟩, ⟨78, true, (180043/500000)⟩, ⟨16, true, (89897/500000)⟩, ⟨478, true, (232107/1000000)⟩, ⟨69, true, (404941/1000000)⟩, ⟨67, true, (87043/500000)⟩, ⟨689, true, (20321/125000)⟩, ⟨469, true, (23371/125000)⟩, ⟨236, true, (119521/1000000)⟩, ⟨78, false, (130731/250000)⟩, ⟨123, true, (152759/500000)⟩, ⟨49, true, (367139/1000000)⟩, ⟨14, true, (323907/1000000)⟩, ⟨47, true, (137907/1000000)⟩, ⟨479, true, (17029/125000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨17, false, (63057/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 20, 21, 22, 23, 24, 25, 27, 31, 32, 40, 42, 49, 51, 59, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 24, [13, 9, 61, 52, 23, 20, 36], ⟨269, true, (114057/500000)⟩⟩, ⟨.polynomial 26, [1, 65, 58], ⟨29, true, (177829/500000)⟩⟩, ⟨.polynomial 63, [3, 67, 6], ⟨48, true, (169479/500000)⟩⟩, ⟨.polynomial 64, [33, 25, 48], ⟨18, false, (745209/1000000)⟩⟩, ⟨.polynomial 67, [64, 62, 8], ⟨248, true, (143763/500000)⟩⟩, ⟨.polynomial 32, [11, 62, 49], ⟨129, true, (316741/1000000)⟩⟩, ⟨.polynomial 33, [64, 5, 25], ⟨289, true, (241841/500000)⟩⟩, ⟨.polynomial 36, [56, 10, 54], ⟨146, true, (70903/200000)⟩⟩]
def state52 : List Endpoint := [⟨146, true, (70903/200000)⟩, ⟨289, true, (241841/500000)⟩, ⟨129, true, (316741/1000000)⟩, ⟨248, true, (143763/500000)⟩, ⟨18, false, (745209/1000000)⟩, ⟨48, true, (169479/500000)⟩, ⟨29, true, (177829/500000)⟩, ⟨269, true, (114057/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 38, [19, 30], ⟨38, true, (35937/250000)⟩⟩, ⟨.polynomial 40, [22], ⟨123, true, (305521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [52, 67, 74, 10, 18, 50], ⟨78, false, (13073/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [53, 68, 75, 11, 13, 32, 63], ⟨367, true, (108067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [54, 69, 76, 12, 29, 11], ⟨679, true, (118319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [55, 70, 77, 13, 76, 6], ⟨789, true, (13757/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [10, 60, 79, 29, 81, 4, 76], ⟨236, true, (59761/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [4, 58, 80, 33, 12, 31], ⟨468, true, (50781/500000)⟩⟩]
def state53 : List Endpoint := [⟨468, true, (50781/500000)⟩, ⟨236, true, (59761/500000)⟩, ⟨789, true, (13757/62500)⟩, ⟨679, true, (118319/1000000)⟩, ⟨367, true, (108067/1000000)⟩, ⟨78, false, (13073/25000)⟩, ⟨123, true, (305521/1000000)⟩, ⟨38, true, (35937/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [5, 59, 81, 34, 40, 43, 23], ⟨469, true, (187017/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 60, 82, 35, 80, 3], ⟨689, true, (40643/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [57, 2, 76, 78, 18, 44, 32], ⟨67, true, (1741/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [57, 63, 76, 25, 14, 29, 26], ⟨478, true, (23231/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [49, 23, 8, 75, 52, 45, 86], ⟨16, true, (179811/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [56, 3, 73, 74, 11, 33, 15], ⟨126, true, (67313/200000)⟩⟩, ⟨.polynomial 68, [23, 87, 6], ⟨48, true, (169497/500000)⟩⟩, ⟨.polynomial 46, [2, 88, 69], ⟨18, true, (365811/1000000)⟩⟩]
def state54 : List Endpoint := [⟨18, true, (365811/1000000)⟩, ⟨48, true, (169497/500000)⟩, ⟨126, true, (67313/200000)⟩, ⟨16, true, (179811/1000000)⟩, ⟨478, true, (23231/100000)⟩, ⟨67, true, (1741/10000)⟩, ⟨689, true, (40643/250000)⟩, ⟨469, true, (187017/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨18, true, (365811/1000000)⟩, ⟨48, true, (169497/500000)⟩, ⟨126, true, (67313/200000)⟩, ⟨478, true, (23231/100000)⟩, ⟨67, true, (1741/10000)⟩, ⟨689, true, (40643/250000)⟩, ⟨469, true, (187017/1000000)⟩, ⟨236, true, (59761/500000)⟩, ⟨679, true, (118319/1000000)⟩, ⟨367, true, (108067/1000000)⟩, ⟨78, false, (13073/25000)⟩, ⟨123, true, (305521/1000000)⟩, ⟨38, true, (35937/250000)⟩, ⟨146, true, (70903/200000)⟩, ⟨29, true, (177829/500000)⟩, ⟨269, true, (114057/500000)⟩, ⟨149, true, (31551/250000)⟩, ⟨49, true, (367139/1000000)⟩, ⟨14, true, (323907/1000000)⟩, ⟨47, true, (137907/1000000)⟩, ⟨479, true, (17029/125000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨29, false, (9951691311/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536009/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 22, 23, 29, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 47, [4, 57, 35], ⟨78, true, (3601/10000)⟩⟩, ⟨.polynomial 48, [8, 53, 48], ⟨234, true, (152761/500000)⟩⟩, ⟨.polynomial 49, [4, 52, 40], ⟨128, true, (104513/200000)⟩⟩, ⟨.polynomial 55, [44, 6, 40], ⟨148, true, (41831/100000)⟩⟩, ⟨.polynomial 56, [43, 40, 12], ⟨169, true, (304319/1000000)⟩⟩, ⟨.polynomial 3, [64, 60, 19, 17, 38], ⟨28, true, (69387/500000)⟩⟩, ⟨.polynomial 58, [49, 22, 48, 2, 29], ⟨489, true, (165489/1000000)⟩⟩, ⟨.polynomial 6, [60, 44, 4, 48, 33], ⟨127, true, (65371/500000)⟩⟩]
def state55 : List Endpoint := [⟨127, true, (65371/500000)⟩, ⟨489, true, (165489/1000000)⟩, ⟨28, true, (69387/500000)⟩, ⟨169, true, (304319/1000000)⟩, ⟨148, true, (41831/100000)⟩, ⟨128, true, (104513/200000)⟩, ⟨234, true, (152761/500000)⟩, ⟨78, true, (3601/10000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 66, [9, 43, 65, 11, 18], ⟨468, true, (25401/250000)⟩⟩, ⟨.polynomial 17, [22, 58, 48, 60, 50, 24, 39], ⟨467, true, (21067/125000)⟩⟩, ⟨.polynomial 20, [4, 16, 65, 62, 24, 1, 39], ⟨46, true, (72237/500000)⟩⟩, ⟨.polynomial 22, [60, 11, 67, 8, 25, 48, 36], ⟨27, true, (169663/1000000)⟩⟩, ⟨.polynomial 24, [10, 7, 65, 56, 23, 18, 40], ⟨269, true, (228139/1000000)⟩⟩, ⟨.polynomial 26, [1, 69, 62], ⟨29, true, (355663/1000000)⟩⟩, ⟨.polynomial 63, [3, 71, 5], ⟨48, true, (169539/500000)⟩⟩, ⟨.polynomial 67, [67, 65, 6], ⟨248, true, (71901/250000)⟩⟩]
def state56 : List Endpoint := [⟨248, true, (71901/250000)⟩, ⟨48, true, (169539/500000)⟩, ⟨29, true, (355663/1000000)⟩, ⟨269, true, (228139/1000000)⟩, ⟨27, true, (169663/1000000)⟩, ⟨46, true, (72237/500000)⟩, ⟨467, true, (21067/125000)⟩, ⟨468, true, (25401/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 32, [8, 65, 52], ⟨129, true, (158371/500000)⟩⟩, ⟨.polynomial 33, [67, 4, 22], ⟨289, true, (483711/1000000)⟩⟩, ⟨.polynomial 36, [59, 8, 57], ⟨146, true, (44317/125000)⟩⟩, ⟨.polynomial 40, [17], ⟨123, true, (152761/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [54, 69, 76, 8, 14, 52], ⟨78, false, (522919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [55, 70, 77, 9, 76, 3], ⟨789, true, (220117/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [1, 57, 79, 26, 7, 25], ⟨468, true, (5081/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [2, 58, 80, 27, 40, 43, 16], ⟨469, true, (187039/1000000)⟩⟩]
def state57 : List Endpoint := [⟨469, true, (187039/1000000)⟩, ⟨468, true, (5081/50000)⟩, ⟨789, true, (220117/1000000)⟩, ⟨78, false, (522919/1000000)⟩, ⟨123, true, (152761/500000)⟩, ⟨146, true, (44317/125000)⟩, ⟨289, true, (483711/1000000)⟩, ⟨129, true, (158371/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨469, true, (187039/1000000)⟩, ⟨468, true, (5081/50000)⟩, ⟨789, true, (220117/1000000)⟩, ⟨78, false, (522919/1000000)⟩, ⟨123, true, (152761/500000)⟩, ⟨146, true, (44317/125000)⟩, ⟨129, true, (158371/500000)⟩, ⟨248, true, (71901/250000)⟩, ⟨29, true, (355663/1000000)⟩, ⟨269, true, (228139/1000000)⟩, ⟨27, true, (169663/1000000)⟩, ⟨46, true, (72237/500000)⟩, ⟨467, true, (21067/125000)⟩, ⟨127, true, (65371/500000)⟩, ⟨489, true, (165489/1000000)⟩, ⟨148, true, (41831/100000)⟩, ⟨128, true, (104513/200000)⟩, ⟨234, true, (152761/500000)⟩, ⟨78, true, (3601/10000)⟩, ⟨67, true, (1741/10000)⟩, ⟨367, true, (108067/1000000)⟩, ⟨14, true, (323907/1000000)⟩, ⟨47, true, (137907/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (171158828926261/251000000000000)⟩, ⟨389, false, (85815637001039/125500000000000)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23, 28, 33, 42, 43, 45, 46, 48, 49, 51, 54, 55, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [3, 30, 49, 19, 47, 2], ⟨689, true, (162573/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [30, 2, 44, 46, 11, 23, 19], ⟨67, true, (87053/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [30, 33, 44, 15, 9, 17, 16], ⟨478, true, (581/2500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [27, 15, 23, 43, 28, 24, 53], ⟨16, true, (179817/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [31, 3, 41, 42, 8, 20, 10], ⟨126, true, (336567/1000000)⟩⟩, ⟨.polynomial 68, [16, 54, 6], ⟨48, true, (169547/500000)⟩⟩, ⟨.polynomial 46, [2, 55, 39], ⟨18, true, (365817/1000000)⟩⟩, ⟨.polynomial 47, [5, 56, 37], ⟨78, true, (180053/500000)⟩⟩]
def state58 : List Endpoint := [⟨78, true, (180053/500000)⟩, ⟨18, true, (365817/1000000)⟩, ⟨48, true, (169547/500000)⟩, ⟨126, true, (336567/1000000)⟩, ⟨16, true, (179817/1000000)⟩, ⟨478, true, (581/2500)⟩, ⟨67, true, (87053/500000)⟩, ⟨689, true, (162573/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 49, [3, 51, 41], ⟨128, true, (522567/1000000)⟩⟩, ⟨.polynomial 51, [49, 46, 9], ⟨349, true, (373039/1000000)⟩⟩, ⟨.polynomial 55, [46, 7, 42], ⟨148, true, (523/1250)⟩⟩, ⟨.polynomial 66, [5, 41, 60, 8, 14], ⟨468, true, (50819/500000)⟩⟩, ⟨.polynomial 17, [17, 54, 46, 56, 48, 21, 40], ⟨467, true, (5267/31250)⟩⟩, ⟨.polynomial 22, [55, 6, 61, 4, 21, 45, 39], ⟨27, true, (33933/200000)⟩⟩, ⟨.polynomial 26, [0, 62, 56], ⟨29, true, (71133/200000)⟩⟩, ⟨.polynomial 67, [60, 58, 3], ⟨248, true, (143819/500000)⟩⟩]
def state59 : List Endpoint := [⟨248, true, (143819/500000)⟩, ⟨29, true, (71133/200000)⟩, ⟨27, true, (33933/200000)⟩, ⟨467, true, (5267/31250)⟩, ⟨468, true, (50819/500000)⟩, ⟨148, true, (523/1250)⟩, ⟨349, true, (373039/1000000)⟩, ⟨128, true, (522567/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨248, true, (143819/500000)⟩, ⟨29, true, (71133/200000)⟩, ⟨467, true, (5267/31250)⟩, ⟨148, true, (523/1250)⟩, ⟨349, true, (373039/1000000)⟩, ⟨78, true, (180053/500000)⟩, ⟨129, true, (158371/500000)⟩, ⟨127, true, (65371/500000)⟩, ⟨234, true, (152761/500000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨129, false, (130801579/251000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 3, 5, 6, 8, 22, 29, 33, 39, 44, 47, 50, 51, 52, 55, 56, 57, 58, 61, 62, 63, 64, 65, 67] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 36, [14, 2, 12], ⟨146, true, (22159/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [11, 12, 19, 8, 9, 18, 5], ⟨347, true, (391789/1000000)⟩⟩]
def state60 : List Endpoint := [⟨347, true, (391789/1000000)⟩, ⟨146, true, (22159/62500)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-71133/200000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-152761/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-143819/500000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-158371/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-523/1250),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-391789/1000000),[])]
def factor11 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-22159/62500),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-180053/500000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor32 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-305209/1000000),[])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (71133/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((71133/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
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
  · have he := hb (⟨234, true, (152761/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((152761/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (143819/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((143819/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (158371/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((158371/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨148, true, (523/1250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((523/1250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (391789/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((391789/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (22159/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((22159/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (180053/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((180053/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((71951/500000),(447187/1000000)), ((27943/125000),(453917/1000000)), ((147963/250000),(434773/500000)), ((120489/200000),(214149/250000)), ((147963/250000),(434773/500000)), ((120489/200000),(214149/250000)), ((34059/62500),(838711/1000000)), ((47087/200000),(4027/8000)), ((11809/62500),(408109/1000000)), ((62697/125000),(382173/500000)), ((403853/500000),1), ((71951/500000),(87947/200000)), ((22103/100000),(12879/25000)), ((834807/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((202389/1000000),(470329/1000000)), ((550961/1000000),(34963/40000)), ((109053/200000),(220/251)), ((536009/1000000),(220/251)), ((536009/1000000),(220/251)), ((222941/500000),(424077/500000)), ((13517/62500),(8623/15625)), ((152193/1000000),(110777/200000)), ((112647/250000),(156699/200000)), ((79179/100000),1), ((3449/25000),(91619/200000)), ((18379/100000),(528279/1000000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(202389/1000000)⟩, ⟨1,11,true,(3449/25000)⟩, ⟨2,2,true,(550961/1000000)⟩, ⟨3,11,false,(51587/100000)⟩, ⟨4,12,true,(18379/100000)⟩, ⟨5,2,false,(34963/40000)⟩, ⟨6,3,true,(109053/200000)⟩, ⟨7,11,false,(91619/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((202389/1000000),(470329/1000000)), ((550961/1000000),(34963/40000)), ((109053/200000),(220/251)), ((536009/1000000),(220/251)), ((536009/1000000),(54109/62500)), ((255689/500000),(423629/500000)), ((4459/20000),(520309/1000000)), ((155891/1000000),(134911/250000)), ((112647/250000),(389273/500000)), ((79179/100000),1), ((3449/25000),(91619/200000)), ((18379/100000),(528279/1000000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,5,false,(54109/62500)⟩, ⟨9,6,false,(423629/500000)⟩, ⟨10,8,false,(134911/250000)⟩, ⟨11,7,false,(520309/1000000)⟩, ⟨12,9,false,(389273/500000)⟩, ⟨13,7,true,(4459/20000)⟩, ⟨14,8,true,(155891/1000000)⟩, ⟨15,6,true,(255689/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((138457/1000000),(470329/1000000)), ((202389/1000000),(470329/1000000)), ((550961/1000000),(13627/15625)), ((109053/200000),(54109/62500)), ((536009/1000000),(34963/40000)), ((109053/200000),(54109/62500)), ((255689/500000),(423629/500000)), ((4459/20000),(520309/1000000)), ((155891/1000000),(211223/500000)), ((97173/200000),(389273/500000)), ((79179/100000),1), ((138457/1000000),(91619/200000)), ((18379/100000),(528279/1000000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨16,8,false,(211223/500000)⟩, ⟨17,9,true,(97173/200000)⟩, ⟨18,3,false,(54109/62500)⟩, ⟨18,5,true,(109053/200000)⟩, ⟨19,4,false,(34963/40000)⟩, ⟨20,0,true,(138457/1000000)⟩, ⟨21,11,true,(138457/1000000)⟩, ⟨22,2,false,(13627/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((138457/1000000),(57087/125000)), ((202389/1000000),(46039/100000)), ((550961/1000000),(13627/15625)), ((73141/125000),(216223/250000)), ((27499/50000),(13627/15625)), ((109053/200000),(216223/250000)), ((255689/500000),(423629/500000)), ((4459/20000),(520309/1000000)), ((155891/1000000),(211223/500000)), ((97173/200000),(389273/500000)), ((79179/100000),1), ((138457/1000000),(91619/200000)), ((18379/100000),(528279/1000000)), ((163501/200000),1)]
def cutGroup3 : List Cut := [⟨23,4,false,(13627/15625)⟩, ⟨24,3,false,(216223/250000)⟩, ⟨25,5,false,(216223/250000)⟩, ⟨26,4,true,(109053/200000)⟩, ⟨27,0,false,(57087/125000)⟩, ⟨27,4,true,(27499/50000)⟩, ⟨28,1,false,(46039/100000)⟩, ⟨28,3,true,(73141/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((6943/50000),(57087/125000)), ((210567/1000000),(46039/100000)), ((112763/200000),(13627/15625)), ((73141/125000),(216223/250000)), ((27499/50000),(13627/15625)), ((73141/125000),(216223/250000)), ((255689/500000),(423629/500000)), ((4459/20000),(520309/1000000)), ((155891/1000000),(211223/500000)), ((97173/200000),(389273/500000)), ((805661/1000000),1), ((4393/31250),(91619/200000)), ((18379/100000),(64713/125000)), ((832647/1000000),1)]
def cutGroup4 : List Cut := [⟨29,5,true,(73141/125000)⟩, ⟨30,0,true,(6943/50000)⟩, ⟨0,1,true,(210567/1000000)⟩, ⟨31,10,true,(805661/1000000)⟩, ⟨31,13,true,(832647/1000000)⟩, ⟨32,12,false,(64713/125000)⟩, ⟨1,11,true,(4393/31250)⟩, ⟨2,2,true,(112763/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((6943/50000),(57087/125000)), ((210567/1000000),(46039/100000)), ((112763/200000),(217901/250000)), ((73141/125000),(216223/250000)), ((27499/50000),(13627/15625)), ((73141/125000),(858499/1000000)), ((255689/500000),(420659/500000)), ((232737/1000000),(254667/500000)), ((155891/1000000),(211223/500000)), ((97173/200000),(3841/5000)), ((805661/1000000),1), ((4393/31250),(111623/250000)), ((214891/1000000),(64713/125000)), ((832647/1000000),1)]
def cutGroup5 : List Cut := [⟨4,12,true,(214891/1000000)⟩, ⟨5,2,false,(217901/250000)⟩, ⟨7,11,false,(111623/250000)⟩, ⟨8,5,false,(858499/1000000)⟩, ⟨9,6,false,(420659/500000)⟩, ⟨11,7,false,(254667/500000)⟩, ⟨12,9,false,(3841/5000)⟩, ⟨13,7,true,(232737/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((8793/62500),(57087/125000)), ((210567/1000000),(46039/100000)), ((112763/200000),(217901/250000)), ((73141/125000),(858499/1000000)), ((27499/50000),(217901/250000)), ((73141/125000),(858499/1000000)), ((265263/500000),(420659/500000)), ((232737/1000000),(254667/500000)), ((182711/1000000),(411419/1000000)), ((499279/1000000),(3841/5000)), ((805661/1000000),1), ((8793/62500),(111623/250000)), ((214891/1000000),(64713/125000)), ((832647/1000000),1)]
def cutGroup6 : List Cut := [⟨14,8,true,(182711/1000000)⟩, ⟨15,6,true,(265263/500000)⟩, ⟨16,8,false,(411419/1000000)⟩, ⟨17,9,true,(499279/1000000)⟩, ⟨18,3,false,(858499/1000000)⟩, ⟨19,4,false,(217901/250000)⟩, ⟨20,0,true,(8793/62500)⟩, ⟨21,11,true,(8793/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((8793/62500),(224573/500000)), ((210567/1000000),(113883/250000)), ((112763/200000),(21761/25000)), ((147963/250000),(171627/200000)), ((73141/125000),(21761/25000)), ((73141/125000),(171627/200000)), ((265263/500000),(420659/500000)), ((232737/1000000),(254667/500000)), ((182711/1000000),(411419/1000000)), ((499279/1000000),(3841/5000)), ((805661/1000000),1), ((8793/62500),(111623/250000)), ((214891/1000000),(64713/125000)), ((832647/1000000),1)]
def cutGroup7 : List Cut := [⟨22,2,false,(21761/25000)⟩, ⟨23,4,false,(21761/25000)⟩, ⟨24,3,false,(171627/200000)⟩, ⟨25,5,false,(171627/200000)⟩, ⟨26,4,true,(73141/125000)⟩, ⟨27,0,false,(224573/500000)⟩, ⟨28,1,false,(113883/250000)⟩, ⟨28,3,true,(147963/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((17617/125000),(224573/500000)), ((27943/125000),(113883/250000)), ((73141/125000),(21761/25000)), ((147963/250000),(171627/200000)), ((73141/125000),(21761/25000)), ((147963/250000),(171627/200000)), ((265263/500000),(420659/500000)), ((232737/1000000),(254667/500000)), ((182711/1000000),(411419/1000000)), ((499279/1000000),(3841/5000)), ((403853/500000),1), ((143763/1000000),(111623/250000)), ((214891/1000000),(12879/25000)), ((834807/1000000),1)]
def cutGroup8 : List Cut := [⟨29,5,true,(147963/250000)⟩, ⟨33,2,true,(73141/125000)⟩, ⟨30,0,true,(17617/125000)⟩, ⟨0,1,true,(27943/125000)⟩, ⟨31,10,true,(403853/500000)⟩, ⟨31,13,true,(834807/1000000)⟩, ⟨32,12,false,(12879/25000)⟩, ⟨1,11,true,(143763/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((17617/125000),(224573/500000)), ((27943/125000),(113883/250000)), ((73141/125000),(108727/125000)), ((147963/250000),(171627/200000)), ((73141/125000),(21761/25000)), ((147963/250000),(428397/500000)), ((265263/500000),(838711/1000000)), ((47087/200000),(4027/8000)), ((182711/1000000),(411419/1000000)), ((499279/1000000),(382173/500000)), ((403853/500000),1), ((143763/1000000),(87947/200000)), ((22103/100000),(12879/25000)), ((834807/1000000),1)]
def cutGroup9 : List Cut := [⟨4,12,true,(22103/100000)⟩, ⟨5,2,false,(108727/125000)⟩, ⟨7,11,false,(87947/200000)⟩, ⟨8,5,false,(428397/500000)⟩, ⟨9,6,false,(838711/1000000)⟩, ⟨11,7,false,(4027/8000)⟩, ⟨12,9,false,(382173/500000)⟩, ⟨13,7,true,(47087/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((71951/500000),(224573/500000)), ((27943/125000),(113883/250000)), ((73141/125000),(108727/125000)), ((147963/250000),(428397/500000)), ((73141/125000),(108727/125000)), ((147963/250000),(428397/500000)), ((34059/62500),(838711/1000000)), ((47087/200000),(4027/8000)), ((11809/62500),(408109/1000000)), ((62697/125000),(382173/500000)), ((403853/500000),1), ((71951/500000),(87947/200000)), ((22103/100000),(12879/25000)), ((834807/1000000),1)]
def cutGroup10 : List Cut := [⟨14,8,true,(11809/62500)⟩, ⟨15,6,true,(34059/62500)⟩, ⟨16,8,false,(408109/1000000)⟩, ⟨17,9,true,(62697/125000)⟩, ⟨18,3,false,(428397/500000)⟩, ⟨19,4,false,(108727/125000)⟩, ⟨20,0,true,(71951/500000)⟩, ⟨21,11,true,(71951/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((71951/500000),(447187/1000000)), ((27943/125000),(453917/1000000)), ((73141/125000),(434773/500000)), ((120489/200000),(214149/250000)), ((147963/250000),(434773/500000)), ((147963/250000),(214149/250000)), ((34059/62500),(838711/1000000)), ((47087/200000),(4027/8000)), ((11809/62500),(408109/1000000)), ((62697/125000),(382173/500000)), ((403853/500000),1), ((71951/500000),(87947/200000)), ((22103/100000),(12879/25000)), ((834807/1000000),1)]
def cutGroup11 : List Cut := [⟨22,2,false,(434773/500000)⟩, ⟨23,4,false,(434773/500000)⟩, ⟨24,3,false,(214149/250000)⟩, ⟨25,5,false,(214149/250000)⟩, ⟨26,4,true,(147963/250000)⟩, ⟨27,0,false,(447187/1000000)⟩, ⟨28,1,false,(453917/1000000)⟩, ⟨28,3,true,(120489/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨29,5,true,(120489/200000)⟩, ⟨33,2,true,(147963/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  exact coordinate_bounds p hbox hs hstate60


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (5,6,8) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (3,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) false] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-465341937/7812500000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-29170884739/250000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-227856729/1250000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-22669166161/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-57838513479/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-5295419/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-16170670991/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-174765321/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-1411305677/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4601098357/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-183743/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-42755266709/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2854238643/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-153811630411/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb19 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,6,8) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (15844450297/25000000000)⟩, ⟨179, false, (60354141559/250000000000)⟩, ⟨156, false, (13208051503/20000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨145, false, (79511/200000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨139, false, (65604792623/100000000000)⟩, ⟨138, false, (152468995857/250000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨349, false, (90724080239/125000000000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨245, false, (27728534347/50000000000)⟩, ⟨234, false, (69170341149/125000000000)⟩, ⟨89, false, (428049/500000)⟩, ⟨19, false, (4589393013/12500000000)⟩, ⟨18, false, (356347/500000)⟩, ⟨59, false, (69399156321/125000000000)⟩, ⟨15, false, (154930054231/250000000000)⟩, ⟨49, false, (75474624071/100000000000)⟩, ⟨48, false, (356347/500000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨34, false, (401593479157/500000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨28, false, (13922535941/31250000000)⟩, ⟨12, false, (161751961199/500000000000)⟩, ⟨25, false, (639780885623/1000000000000)⟩, ⟨24, false, (633024705053/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (90637071949/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (189284997/1953125000)⟩, ⟨145, true, (35851/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (147963/250000)⟩, ⟨349, true, (80600496537/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (65227/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (16170670991/100000000000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (57838513479/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨245, true, (47514215279/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (43423508937/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨35, true, (147963/250000)⟩, ⟨28, true, (29057627203/250000000000)⟩, ⟨27, true, (12081454393/125000000000)⟩, ⟨26, true, (2472004611/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (30800817049/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (15844450297/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((15844450297/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,9) true (60354141559/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((60354141559/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (13208051503/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((13208051503/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (356347/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((356347/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (79511/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((79511/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (57121141217/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((57121141217/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (65604792623/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((65604792623/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (152468995857/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((152468995857/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (434773/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((434773/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (90724080239/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((90724080239/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (214149/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((214149/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (77756149379/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((77756149379/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (126594377207/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((126594377207/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (34585970779/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((34585970779/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (214149/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((214149/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (27728534347/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((27728534347/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (69170341149/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((69170341149/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (428049/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((428049/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (4589393013/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((4589393013/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (356347/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((356347/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (69399156321/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((69399156321/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (154930054231/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((154930054231/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (75474624071/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((75474624071/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (356347/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((356347/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (356347/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((356347/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (204637286457/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((204637286457/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (401593479157/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((401593479157/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (481304073441/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((481304073441/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (13922535941/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((13922535941/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (161751961199/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((161751961199/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (639780885623/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((639780885623/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (633024705053/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((633024705053/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (90637071949/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-90637071949/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (189284997/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-189284997/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (35851/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-35851/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (147963/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-147963/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (80600496537/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-80600496537/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (65227/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-65227/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,6) false (16170670991/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-16170670991/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (49799225607/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-49799225607/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (57838513479/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-57838513479/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (120489/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-120489/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (47514215279/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-47514215279/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (0,5,8) false (43423508937/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-43423508937/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (98406520843/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-98406520843/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (147963/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-147963/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (29057627203/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-29057627203/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (12081454393/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-12081454393/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (2472004611/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-2472004611/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (30800817049/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-30800817049/125000000000))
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
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,4,9⟩
def clause : Clause := [[(-1,[28, 489]), (1,[48, 289]), (-1,[89, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(1,[67, 248]), (-1,[678, 24]), (-1,[78, 246]), (-1,[68, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 2 7 9
def clause : Clause := [[(1,[27, 689]), (-1,[279, 68]), (-1,[79, 268]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (-1,[126, 369]), (1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (-1,[68, 478]), (1,[78, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(1,[134, 269]), (-1,[149, 236]), (-1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(-1,[128, 369]), (-1,[189, 236]), (1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (1,[38, 269]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(1,[17]), (1,[78]), (-1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(-1,[26, 469]), (1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C50.terms (by simpa [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.1
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [89, 75, 61], ⟨29, true, (282651/1000000)⟩⟩, ⟨.polynomial 0, [28, 76, 62], ⟨27, false, (59061/200000)⟩⟩, ⟨.polynomial 1, [66, 65, 38], ⟨128, true, (173853/500000)⟩⟩, ⟨.polynomial 2, [10, 55, 39], ⟨136, false, (105969/250000)⟩⟩, ⟨.polynomial 3, [4, 38, 37], ⟨789, false, (447779/1000000)⟩⟩, ⟨.polynomial 4, [98, 89, 96, 92, 35], ⟨13, true, (126589/1000000)⟩⟩, ⟨.polynomial 5, [99, 75, 97, 79, 37], ⟨123, true, (16187/125000)⟩⟩, ⟨.polynomial 6, [100, 67, 94, 80, 33], ⟨235, true, (110347/500000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (110347/500000)⟩, ⟨123, true, (16187/125000)⟩, ⟨13, true, (126589/1000000)⟩, ⟨789, false, (447779/1000000)⟩, ⟨136, false, (105969/250000)⟩, ⟨128, true, (173853/500000)⟩, ⟨27, false, (59061/200000)⟩, ⟨29, true, (282651/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [67, 59, 66, 61, 17], ⟨136, true, (31169/250000)⟩⟩, ⟨.polynomial 8, [75, 55, 74, 56, 24], ⟨489, true, (113597/1000000)⟩⟩, ⟨.polynomial 9, [70, 49, 65, 56, 14], ⟨359, true, (21121/125000)⟩⟩, ⟨.polynomial 10, [80, 45, 8, 55, 14], ⟨127, true, (24797/200000)⟩⟩, ⟨.polynomial 11, [71, 51, 65, 61, 20], ⟨149, true, (120237/1000000)⟩⟩, ⟨.polynomial 12, [72, 47, 67, 57, 16], ⟨137, true, (126967/1000000)⟩⟩, ⟨.polynomial 13, [72, 49, 65, 59, 10], ⟨469, true, (122427/1000000)⟩⟩, ⟨.polynomial 14, [91, 76, 90, 77, 10], ⟨27, true, (115891/1000000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (115891/1000000)⟩, ⟨469, true, (122427/1000000)⟩, ⟨137, true, (126967/1000000)⟩, ⟨149, true, (120237/1000000)⟩, ⟨127, true, (24797/200000)⟩, ⟨359, true, (21121/125000)⟩, ⟨489, true, (113597/1000000)⟩, ⟨136, true, (31169/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [104, 66, 90, 87, 27], ⟨38, true, (12471/100000)⟩⟩, ⟨.polynomial 16, [105, 7, 91, 83, 40], ⟨289, true, (290207/1000000)⟩⟩, ⟨.polynomial 17, [100, 54, 95, 58, 37], ⟨568, true, (25993/250000)⟩⟩, ⟨.polynomial 18, [104, 80, 94, 84, 46], ⟨479, true, (130889/1000000)⟩⟩, ⟨.polynomial 19, [101, 10, 94, 66, 42], ⟨589, true, (127507/1000000)⟩⟩, ⟨.polynomial 20, [89, 95, 6, 109, 86, 98, 44], ⟨269, true, (162513/1000000)⟩⟩, ⟨.polynomial 21, [58, 114, 99, 91, 101, 90, 35], ⟨16, true, (94773/500000)⟩⟩, ⟨.polynomial 22, [55, 115, 99, 91, 100, 90, 36], ⟨67, true, (6359/50000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (6359/50000)⟩, ⟨16, true, (94773/500000)⟩, ⟨269, true, (162513/1000000)⟩, ⟨589, true, (127507/1000000)⟩, ⟨479, true, (130889/1000000)⟩, ⟨568, true, (25993/250000)⟩, ⟨289, true, (290207/1000000)⟩, ⟨38, true, (12471/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [84, 114, 110, 96, 111, 92, 50], ⟨256, true, (53689/500000)⟩⟩, ⟨.polynomial 24, [107, 86, 4, 9, 106, 87, 42], ⟨257, true, (77679/500000)⟩⟩, ⟨.polynomial 25, [71, 87, 63, 91, 70, 4, 38], ⟨467, true, (30851/200000)⟩⟩, ⟨.polynomial 26, [71, 9, 61, 92, 70, 88, 39], ⟨478, true, (177707/1000000)⟩⟩, ⟨.polynomial 27, [114, 14, 76, 22, 111, 87, 36], ⟨47, true, (117071/1000000)⟩⟩, ⟨.polynomial 28, [90, 108, 104, 26, 28, 63, 29], ⟨27, true, (66719/500000)⟩⟩, ⟨.polynomial 28, [91, 109, 105, 27, 29, 64, 28], ⟨189, true, (143191/500000)⟩⟩, ⟨.polynomial 29, [89, 0, 82, 74, 87, 67, 38], ⟨469, true, (67689/500000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (67689/500000)⟩, ⟨189, true, (143191/500000)⟩, ⟨27, true, (66719/500000)⟩, ⟨47, true, (117071/1000000)⟩, ⟨478, true, (177707/1000000)⟩, ⟨467, true, (30851/200000)⟩, ⟨257, true, (77679/500000)⟩, ⟨256, true, (53689/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨469, true, (67689/500000)⟩, ⟨27, true, (66719/500000)⟩, ⟨47, true, (117071/1000000)⟩, ⟨478, true, (177707/1000000)⟩, ⟨467, true, (30851/200000)⟩, ⟨257, true, (77679/500000)⟩, ⟨256, true, (53689/500000)⟩, ⟨67, true, (6359/50000)⟩, ⟨16, true, (94773/500000)⟩, ⟨589, true, (127507/1000000)⟩, ⟨479, true, (130889/1000000)⟩, ⟨568, true, (25993/250000)⟩, ⟨38, true, (12471/100000)⟩, ⟨137, true, (126967/1000000)⟩, ⟨149, true, (120237/1000000)⟩, ⟨127, true, (24797/200000)⟩, ⟨359, true, (21121/125000)⟩, ⟨489, true, (113597/1000000)⟩, ⟨136, true, (31169/250000)⟩, ⟨235, true, (110347/500000)⟩, ⟨123, true, (16187/125000)⟩, ⟨27, false, (59061/200000)⟩, ⟨29, true, (282651/1000000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨179, false, (60354141559/250000000000)⟩, ⟨156, false, (13208051503/20000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨139, false, (65604792623/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨349, false, (90724080239/125000000000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨234, false, (69170341149/125000000000)⟩, ⟨89, false, (428049/500000)⟩, ⟨19, false, (4589393013/12500000000)⟩, ⟨59, false, (69399156321/125000000000)⟩, ⟨15, false, (154930054231/250000000000)⟩, ⟨48, false, (356347/500000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨28, false, (13922535941/31250000000)⟩, ⟨12, false, (161751961199/500000000000)⟩, ⟨25, false, (639780885623/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (147963/250000)⟩, ⟨349, true, (80600496537/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨245, true, (47514215279/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (43423508937/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨35, true, (147963/250000)⟩, ⟨28, true, (29057627203/250000000000)⟩, ⟨26, true, (2472004611/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (30800817049/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 33, 34, 35, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 52, 53, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 78, 79, 81, 83, 84, 87, 88, 89, 90, 91, 93, 95, 97, 98, 100, 101, 102, 103, 105, 106, 107, 109, 110, 112, 113, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [69, 80, 79, 70, 22, 48, 21], ⟨689, true, (147591/1000000)⟩⟩, ⟨.polynomial 31, [78, 52, 75, 63, 21, 1, 32], ⟨269, true, (35349/200000)⟩⟩, ⟨.polynomial 32, [95, 56, 21, 81, 90, 71, 49], ⟨379, true, (8227/62500)⟩⟩, ⟨.polynomial 33, [95, 2, 76, 81, 93, 20, 35], ⟨46, true, (72111/500000)⟩⟩, ⟨.polynomial 34, [5, 48, 73], ⟨79, false, (254867/1000000)⟩⟩, ⟨.polynomial 34, [6, 84, 74], ⟨29, true, (159719/500000)⟩⟩, ⟨.polynomial 35, [2, 86, 63], ⟨48, true, (165111/500000)⟩⟩, ⟨.polynomial 36, [9, 86, 17], ⟨49, true, (2131/6250)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (2131/6250)⟩, ⟨48, true, (165111/500000)⟩, ⟨29, true, (159719/500000)⟩, ⟨79, false, (254867/1000000)⟩, ⟨46, true, (72111/500000)⟩, ⟨379, true, (8227/62500)⟩, ⟨269, true, (35349/200000)⟩, ⟨689, true, (147591/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [16, 88, 60], ⟨18, true, (187773/500000)⟩⟩, ⟨.polynomial 38, [16, 89, 57], ⟨78, true, (15659/50000)⟩⟩, ⟨.polynomial 39, [90, 47, 9], ⟨69, false, (615507/1000000)⟩⟩, ⟨.polynomial 40, [17, 81, 22], ⟨258, true, (6087/20000)⟩⟩, ⟨.polynomial 41, [27, 81, 61], ⟨129, true, (61997/200000)⟩⟩, ⟨.polynomial 42, [83, 11, 12], ⟨289, true, (52167/125000)⟩⟩, ⟨.polynomial 43, [32, 77, 66], ⟨138, true, (77669/250000)⟩⟩, ⟨.polynomial 44, [28, 12, 64], ⟨139, true, (351599/1000000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (351599/1000000)⟩, ⟨138, true, (77669/250000)⟩, ⟨289, true, (52167/125000)⟩, ⟨129, true, (61997/200000)⟩, ⟨258, true, (6087/20000)⟩, ⟨69, false, (615507/1000000)⟩, ⟨78, true, (15659/50000)⟩, ⟨18, true, (187773/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [74, 20, 69], ⟨146, true, (68051/200000)⟩⟩, ⟨.polynomial 46, [75, 20, 67], ⟨148, true, (363707/1000000)⟩⟩, ⟨.polynomial 47, [12, 7], ⟨26, true, (63621/500000)⟩⟩, ⟨.polynomial 48, [1, 42], ⟨489, true, (6919/50000)⟩⟩, ⟨.polynomial 49, [97], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 50, [107], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 51, [90], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,1, false⟩, [67, 92, 102, 24, 69, 61], ⟨17, false, (11511/40000)⟩⟩]
def state6 : List Endpoint := [⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (6919/50000)⟩, ⟨26, true, (63621/500000)⟩, ⟨148, true, (363707/1000000)⟩, ⟨146, true, (68051/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [68, 93, 103, 25, 113, 61], ⟨78, false, (502801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,8, true⟩, [69, 94, 104, 26, 70, 57], ⟨278, false, (563159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [70, 95, 105, 27, 114, 45, 42], ⟨357, true, (130337/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,1, false⟩, [71, 96, 106, 28, 5, 6, 55], ⟨137, false, (294699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [72, 97, 107, 29, 115, 103, 87], ⟨457, true, (131813/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [73, 98, 108, 30, 22, 101, 9], ⟨478, true, (202619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [74, 99, 109, 31, 22, 101], ⟨479, true, (142861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [75, 100, 110, 32, 115, 19, 40], ⟨578, true, (44189/200000)⟩⟩]
def state7 : List Endpoint := [⟨578, true, (44189/200000)⟩, ⟨479, true, (142861/1000000)⟩, ⟨478, true, (202619/1000000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨137, false, (294699/1000000)⟩, ⟨357, true, (130337/500000)⟩, ⟨278, false, (563159/1000000)⟩, ⟨78, false, (502801/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [76, 101, 111, 33, 110, 18], ⟨789, true, (214737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [75, 91, 115, 35, 116, 92, 88], ⟨579, true, (117271/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [75, 91, 114, 30, 127, 111, 110], ⟨236, true, (117271/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [76, 92, 115, 31, 77, 61], ⟨146, false, (309847/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [75, 2, 115, 121, 17, 42, 34], ⟨267, true, (123193/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [12, 85, 117, 44, 32, 74], ⟨69, false, (117309/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [13, 86, 118, 45, 32, 107, 70], ⟨269, false, (206817/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [14, 87, 119, 46, 126, 10, 99], ⟨456, true, (5969/50000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (5969/50000)⟩, ⟨269, false, (206817/500000)⟩, ⟨69, false, (117309/200000)⟩, ⟨267, true, (123193/1000000)⟩, ⟨146, false, (309847/500000)⟩, ⟨236, true, (117271/1000000)⟩, ⟨579, true, (117271/1000000)⟩, ⟨789, true, (214737/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨456, true, (5969/50000)⟩, ⟨269, false, (206817/500000)⟩, ⟨69, false, (117309/200000)⟩, ⟨267, true, (123193/1000000)⟩, ⟨146, false, (309847/500000)⟩, ⟨236, true, (117271/1000000)⟩, ⟨579, true, (117271/1000000)⟩, ⟨789, true, (214737/1000000)⟩, ⟨578, true, (44189/200000)⟩, ⟨479, true, (142861/1000000)⟩, ⟨478, true, (202619/1000000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨137, false, (294699/1000000)⟩, ⟨357, true, (130337/500000)⟩, ⟨278, false, (563159/1000000)⟩, ⟨78, false, (502801/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (6919/50000)⟩, ⟨148, true, (363707/1000000)⟩, ⟨146, true, (68051/200000)⟩, ⟨139, true, (351599/1000000)⟩, ⟨138, true, (77669/250000)⟩, ⟨129, true, (61997/200000)⟩, ⟨78, true, (15659/50000)⟩, ⟨18, true, (187773/500000)⟩, ⟨49, true, (2131/6250)⟩, ⟨48, true, (165111/500000)⟩, ⟨29, true, (159719/500000)⟩, ⟨46, true, (72111/500000)⟩, ⟨379, true, (8227/62500)⟩, ⟨269, true, (35349/200000)⟩, ⟨27, true, (66719/500000)⟩, ⟨47, true, (117071/1000000)⟩, ⟨257, true, (77679/500000)⟩, ⟨67, true, (6359/50000)⟩, ⟨38, true, (12471/100000)⟩, ⟨149, true, (120237/1000000)⟩, ⟨127, true, (24797/200000)⟩, ⟨136, true, (31169/250000)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨179, false, (60354141559/250000000000)⟩, ⟨156, false, (13208051503/20000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨349, false, (90724080239/125000000000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨234, false, (69170341149/125000000000)⟩, ⟨89, false, (428049/500000)⟩, ⟨19, false, (4589393013/12500000000)⟩, ⟨15, false, (154930054231/250000000000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (147963/250000)⟩, ⟨349, true, (80600496537/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨245, true, (47514215279/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨35, true, (147963/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (30800817049/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 30, 31, 32, 33, 34, 36, 37, 38, 41, 42, 45, 47, 52, 54, 55, 58, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 88, 89, 90, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 125, 127, 128, 131, 132, 133] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [15, 62, 91, 37, 29, 10], ⟨468, true, (24639/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [16, 63, 92, 38, 29, 10, 21], ⟨469, true, (88339/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, false⟩, [17, 64, 93, 39, 59, 46, 45], ⟨169, false, (51189/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [18, 65, 94, 40, 92, 10], ⟨689, true, (168083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [59, 82, 88, 9, 40, 17, 15], ⟨567, true, (78713/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [58, 4, 86, 89, 39, 40, 31], ⟨67, true, (152943/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [59, 5, 87, 90, 36, 34, 95], ⟨69, true, (386003/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [60, 6, 88, 91, 87, 16, 14], ⟨679, true, (60919/500000)⟩⟩]
def state9 : List Endpoint := [⟨679, true, (60919/500000)⟩, ⟨69, true, (386003/1000000)⟩, ⟨67, true, (152943/1000000)⟩, ⟨567, true, (78713/500000)⟩, ⟨689, true, (168083/1000000)⟩, ⟨169, false, (51189/100000)⟩, ⟨469, true, (88339/500000)⟩, ⟨468, true, (24639/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [60, 71, 88, 48, 96, 87, 84], ⟨347, true, (91461/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [61, 72, 89, 49, 14, 50, 82], ⟨367, true, (4131/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [62, 73, 90, 50, 94, 32, 8], ⟨467, true, (79449/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [63, 74, 91, 51, 94, 32, 31], ⟨478, true, (51397/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [26, 74, 93, 15, 94, 21, 32], ⟨469, true, (91029/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [62, 0, 86, 91, 112, 111, 43], ⟨26, true, (141671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [63, 1, 87, 92, 33, 99, 39], ⟨126, true, (64883/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [64, 2, 88, 93, 94, 38], ⟨136, true, (66989/500000)⟩⟩]
def state10 : List Endpoint := [⟨136, true, (66989/500000)⟩, ⟨126, true, (64883/200000)⟩, ⟨26, true, (141671/1000000)⟩, ⟨469, true, (91029/500000)⟩, ⟨478, true, (51397/250000)⟩, ⟨467, true, (79449/500000)⟩, ⟨367, true, (4131/40000)⟩, ⟨347, true, (91461/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [63, 12, 89, 90, 34, 43, 108], ⟨16, true, (193733/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [21, 83, 6, 86, 102, 2], ⟨127, true, (139097/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [64, 82, 6, 87, 97, 42], ⟨137, true, (1311/10000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [16, 11, 82, 85, 116, 5, 49], ⟨27, true, (142981/1000000)⟩⟩, ⟨.polynomial 0, [0, 110, 100], ⟨29, true, (328981/1000000)⟩⟩, ⟨.polynomial 52, [52, 112, 20], ⟨48, true, (167889/500000)⟩⟩, ⟨.polynomial 53, [57, 112, 31], ⟨49, true, (88233/250000)⟩⟩, ⟨.polynomial 54, [117, 113, 29], ⟨59, true, (303271/1000000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (303271/1000000)⟩, ⟨49, true, (88233/250000)⟩, ⟨48, true, (167889/500000)⟩, ⟨29, true, (328981/1000000)⟩, ⟨27, true, (142981/1000000)⟩, ⟨137, true, (1311/10000)⟩, ⟨127, true, (139097/1000000)⟩, ⟨16, true, (193733/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨59, true, (303271/1000000)⟩, ⟨49, true, (88233/250000)⟩, ⟨48, true, (167889/500000)⟩, ⟨29, true, (328981/1000000)⟩, ⟨137, true, (1311/10000)⟩, ⟨127, true, (139097/1000000)⟩, ⟨16, true, (193733/1000000)⟩, ⟨136, true, (66989/500000)⟩, ⟨126, true, (64883/200000)⟩, ⟨26, true, (141671/1000000)⟩, ⟨469, true, (91029/500000)⟩, ⟨478, true, (51397/250000)⟩, ⟨467, true, (79449/500000)⟩, ⟨367, true, (4131/40000)⟩, ⟨347, true, (91461/250000)⟩, ⟨679, true, (60919/500000)⟩, ⟨69, true, (386003/1000000)⟩, ⟨67, true, (152943/1000000)⟩, ⟨567, true, (78713/500000)⟩, ⟨689, true, (168083/1000000)⟩, ⟨456, true, (5969/50000)⟩, ⟨269, false, (206817/500000)⟩, ⟨69, false, (117309/200000)⟩, ⟨236, true, (117271/1000000)⟩, ⟨789, true, (214737/1000000)⟩, ⟨578, true, (44189/200000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨137, false, (294699/1000000)⟩, ⟨78, false, (502801/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨379, true, (8227/62500)⟩, ⟨269, true, (35349/200000)⟩, ⟨38, true, (12471/100000)⟩, ⟨149, true, (120237/1000000)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨156, false, (13208051503/20000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨349, false, (90724080239/125000000000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨15, false, (154930054231/250000000000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (147963/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨245, true, (47514215279/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨35, true, (147963/250000)⟩, ⟨24, true, (30800817049/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 29, 31, 32, 35, 36, 39, 40, 41, 42, 43, 56, 57, 62, 63, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 113, 114, 115, 117, 118, 119, 120, 122, 123] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 55, [6, 80, 57], ⟨18, true, (379733/1000000)⟩⟩, ⟨.polynomial 56, [18, 81, 55], ⟨78, true, (338943/1000000)⟩⟩, ⟨.polynomial 57, [25, 76, 71], ⟨234, true, (303271/1000000)⟩⟩, ⟨.polynomial 1, [11, 75, 60], ⟨128, true, (102083/200000)⟩⟩, ⟨.polynomial 58, [9, 75, 59], ⟨129, true, (325097/1000000)⟩⟩, ⟨.polynomial 59, [77, 39, 24], ⟨289, true, (109457/250000)⟩⟩, ⟨.polynomial 60, [75, 71, 16], ⟨349, true, (184029/500000)⟩⟩, ⟨.polynomial 2, [14, 73, 64], ⟨138, true, (159989/500000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (159989/500000)⟩, ⟨349, true, (184029/500000)⟩, ⟨289, true, (109457/250000)⟩, ⟨129, true, (325097/1000000)⟩, ⟨128, true, (102083/200000)⟩, ⟨234, true, (303271/1000000)⟩, ⟨78, true, (338943/1000000)⟩, ⟨18, true, (379733/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [12, 41, 63], ⟨139, true, (88933/250000)⟩⟩, ⟨.polynomial 62, [22, 75, 63], ⟨378, true, (11571/40000)⟩⟩, ⟨.polynomial 63, [71, 22, 68], ⟨146, true, (172449/500000)⟩⟩, ⟨.polynomial 64, [72, 22, 67], ⟨148, true, (97897/250000)⟩⟩, ⟨.polynomial 65, [72, 30, 70], ⟨156, true, (171713/500000)⟩⟩, ⟨.polynomial 66, [73, 38, 69], ⟨158, true, (81389/200000)⟩⟩, ⟨.polynomial 67, [72, 69, 29], ⟨169, true, (153919/500000)⟩⟩, ⟨.polynomial 3, [71, 70, 39], ⟨189, true, (400737/1000000)⟩⟩]
def state13 : List Endpoint := [⟨189, true, (400737/1000000)⟩, ⟨169, true, (153919/500000)⟩, ⟨158, true, (81389/200000)⟩, ⟨156, true, (171713/500000)⟩, ⟨148, true, (97897/250000)⟩, ⟨146, true, (172449/500000)⟩, ⟨378, true, (11571/40000)⟩, ⟨139, true, (88933/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [102, 94, 19, 51, 68], ⟨28, true, (128971/1000000)⟩⟩, ⟨.polynomial 69, [80, 53, 79, 5, 47], ⟨489, true, (77777/500000)⟩⟩, ⟨.polynomial 70, [81, 77, 80, 4, 48], ⟨589, true, (18993/125000)⟩⟩, ⟨.polynomial 10, [94, 75, 15, 80, 59], ⟨127, true, (145217/1000000)⟩⟩, ⟨.polynomial 11, [90, 79, 11, 84, 62], ⟨149, true, (132891/1000000)⟩⟩, ⟨.polynomial 12, [91, 77, 13, 82, 61], ⟨137, true, (66157/500000)⟩⟩, ⟨.polynomial 71, [45, 7, 30, 87, 43], ⟨136, true, (20027/125000)⟩⟩, ⟨.polynomial 72, [37, 79, 13, 84, 50], ⟨478, true, (206739/1000000)⟩⟩]
def state14 : List Endpoint := [⟨478, true, (206739/1000000)⟩, ⟨136, true, (20027/125000)⟩, ⟨137, true, (66157/500000)⟩, ⟨149, true, (132891/1000000)⟩, ⟨127, true, (145217/1000000)⟩, ⟨589, true, (18993/125000)⟩, ⟨489, true, (77777/500000)⟩, ⟨28, true, (128971/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 73, [26, 78, 104, 0, 52], ⟨468, true, (50173/500000)⟩⟩, ⟨.polynomial 18, [26, 96, 104, 98, 78], ⟨479, true, (72587/500000)⟩⟩, ⟨.polynomial 21, [83, 111, 106, 101, 25, 100, 73], ⟨16, true, (8259/40000)⟩⟩, ⟨.polynomial 74, [6, 50, 18, 101, 20, 35, 71], ⟨269, true, (196207/1000000)⟩⟩, ⟨.polynomial 25, [17, 99, 86, 101, 89, 0, 74], ⟨467, true, (34509/200000)⟩⟩, ⟨.polynomial 26, [90, 23, 85, 102, 17, 100, 75], ⟨478, true, (28187/125000)⟩⟩, ⟨.polynomial 27, [113, 8, 56, 61, 112, 100, 72], ⟨47, true, (73233/500000)⟩⟩, ⟨.polynomial 75, [107, 8, 51, 63, 105, 98, 75], ⟨256, true, (138687/1000000)⟩⟩]
def state15 : List Endpoint := [⟨256, true, (138687/1000000)⟩, ⟨47, true, (73233/500000)⟩, ⟨478, true, (28187/125000)⟩, ⟨467, true, (34509/200000)⟩, ⟨269, true, (196207/1000000)⟩, ⟨16, true, (8259/40000)⟩, ⟨479, true, (72587/500000)⟩, ⟨468, true, (50173/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨256, true, (138687/1000000)⟩, ⟨47, true, (73233/500000)⟩, ⟨478, true, (28187/125000)⟩, ⟨467, true, (34509/200000)⟩, ⟨16, true, (8259/40000)⟩, ⟨479, true, (72587/500000)⟩, ⟨468, true, (50173/500000)⟩, ⟨149, true, (132891/1000000)⟩, ⟨127, true, (145217/1000000)⟩, ⟨589, true, (18993/125000)⟩, ⟨489, true, (77777/500000)⟩, ⟨28, true, (128971/1000000)⟩, ⟨189, true, (400737/1000000)⟩, ⟨169, true, (153919/500000)⟩, ⟨156, true, (171713/500000)⟩, ⟨129, true, (325097/1000000)⟩, ⟨128, true, (102083/200000)⟩, ⟨234, true, (303271/1000000)⟩, ⟨78, true, (338943/1000000)⟩, ⟨18, true, (379733/1000000)⟩, ⟨59, true, (303271/1000000)⟩, ⟨29, true, (328981/1000000)⟩, ⟨126, true, (64883/200000)⟩, ⟨26, true, (141671/1000000)⟩, ⟨469, true, (91029/500000)⟩, ⟨69, true, (386003/1000000)⟩, ⟨67, true, (152943/1000000)⟩, ⟨689, true, (168083/1000000)⟩, ⟨269, false, (206817/500000)⟩, ⟨69, false, (117309/200000)⟩, ⟨236, true, (117271/1000000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨78, false, (502801/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨156, false, (13208051503/20000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨349, false, (90724080239/125000000000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨15, false, (154930054231/250000000000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (147963/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨245, true, (47514215279/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨35, true, (147963/250000)⟩, ⟨24, true, (30800817049/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 19, 27, 28, 29, 30, 31, 32, 35, 40, 41, 42, 48, 49, 51, 53, 54, 55, 58, 60, 61, 62, 63, 64, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 76, [11, 65, 78, 30, 21, 66, 45], ⟨36, true, (159441/1000000)⟩⟩, ⟨.polynomial 77, [17, 66, 13, 31, 16, 67, 46], ⟨136, true, (160369/1000000)⟩⟩, ⟨.polynomial 28, [73, 21, 81, 18, 23, 58, 40], ⟨27, true, (178893/1000000)⟩⟩, ⟨.polynomial 78, [89, 30, 80, 28, 14, 68, 31], ⟨38, true, (19197/125000)⟩⟩, ⟨.polynomial 31, [21, 17, 79, 69, 40, 28, 48], ⟨269, true, (58423/250000)⟩⟩, ⟨.polynomial 79, [22, 60, 75, 76, 41, 10, 53], ⟨379, true, (155557/1000000)⟩⟩, ⟨.polynomial 33, [91, 33, 80, 84, 29, 16, 51], ⟨46, true, (41153/250000)⟩⟩, ⟨.polynomial 34, [4, 60, 78], ⟨79, false, (52353/250000)⟩⟩]
def state16 : List Endpoint := [⟨79, false, (52353/250000)⟩, ⟨46, true, (41153/250000)⟩, ⟨379, true, (155557/1000000)⟩, ⟨269, true, (58423/250000)⟩, ⟨38, true, (19197/125000)⟩, ⟨27, true, (178893/1000000)⟩, ⟨136, true, (160369/1000000)⟩, ⟨36, true, (159441/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [5, 87, 79], ⟨29, true, (364893/1000000)⟩⟩, ⟨.polynomial 80, [10, 90, 70], ⟨14, true, (166233/500000)⟩⟩, ⟨.polynomial 35, [3, 90, 16], ⟨48, true, (178979/500000)⟩⟩, ⟨.polynomial 36, [12, 90, 16], ⟨49, true, (1202/3125)⟩⟩, ⟨.polynomial 37, [16, 92, 69], ⟨18, true, (15699/40000)⟩⟩, ⟨.polynomial 81, [46, 45, 69], ⟨18, false, (87197/125000)⟩⟩, ⟨.polynomial 82, [88, 86, 20], ⟨248, true, (143173/500000)⟩⟩, ⟨.polynomial 41, [23, 86, 70], ⟨129, true, (331217/1000000)⟩⟩]
def state17 : List Endpoint := [⟨129, true, (331217/1000000)⟩, ⟨248, true, (143173/500000)⟩, ⟨18, false, (87197/125000)⟩, ⟨18, true, (15699/40000)⟩, ⟨49, true, (1202/3125)⟩, ⟨48, true, (178979/500000)⟩, ⟨14, true, (166233/500000)⟩, ⟨29, true, (364893/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 42, [88, 11, 43], ⟨289, true, (19791/40000)⟩⟩, ⟨.polynomial 43, [15, 83, 74], ⟨138, true, (346369/1000000)⟩⟩, ⟨.polynomial 45, [79, 21, 76], ⟨146, true, (71709/200000)⟩⟩, ⟨.polynomial 46, [80, 21, 75], ⟨148, true, (51437/125000)⟩⟩, ⟨.polynomial 47, [11, 49], ⟨26, true, (77839/500000)⟩⟩, ⟨.polynomial 48, [1, 59], ⟨489, true, (78281/500000)⟩⟩, ⟨.polynomial 49, [39], ⟨123, true, (303271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [76, 94, 102, 20, 34, 72], ⟨78, false, (500339/1000000)⟩⟩]
def state18 : List Endpoint := [⟨78, false, (500339/1000000)⟩, ⟨123, true, (303271/1000000)⟩, ⟨489, true, (78281/500000)⟩, ⟨26, true, (77839/500000)⟩, ⟨148, true, (51437/125000)⟩, ⟨146, true, (71709/200000)⟩, ⟨138, true, (346369/1000000)⟩, ⟨289, true, (19791/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [77, 95, 103, 21, 12, 97], ⟨479, true, (151301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [78, 96, 104, 22, 103, 8], ⟨789, true, (229701/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [77, 87, 107, 27, 46, 88, 85], ⟨579, true, (60219/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [77, 87, 108, 109, 6, 27, 49], ⟨267, true, (42277/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [14, 85, 108, 32, 114, 5, 105], ⟨236, true, (121033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,7, false⟩, [5, 83, 109, 55, 5], ⟨67, false, (314339/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [6, 84, 110, 56, 22, 79], ⟨69, false, (57677/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [7, 85, 111, 57, 22, 102, 76], ⟨269, false, (80679/200000)⟩⟩]
def state19 : List Endpoint := [⟨269, false, (80679/200000)⟩, ⟨69, false, (57677/100000)⟩, ⟨67, false, (314339/1000000)⟩, ⟨236, true, (121033/1000000)⟩, ⟨267, true, (42277/250000)⟩, ⟨579, true, (60219/500000)⟩, ⟨789, true, (229701/1000000)⟩, ⟨479, true, (151301/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [8, 86, 112, 58, 115, 63, 95], ⟨456, true, (11951/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [9, 87, 113, 59, 22, 35], ⟨468, true, (3389/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [10, 88, 114, 60, 22, 9, 12], ⟨469, true, (4907/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [11, 89, 115, 61, 55, 8, 44], ⟨569, true, (41013/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [12, 90, 116, 62, 114, 10], ⟨689, true, (171691/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [84, 3, 109, 111, 34, 38, 55], ⟨67, true, (11573/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [85, 4, 110, 112, 29, 26, 116], ⟨69, true, (423521/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [86, 5, 111, 113, 110, 14, 13], ⟨679, true, (125771/1000000)⟩⟩]
def state20 : List Endpoint := [⟨679, true, (125771/1000000)⟩, ⟨69, true, (423521/1000000)⟩, ⟨67, true, (11573/62500)⟩, ⟨689, true, (171691/1000000)⟩, ⟨569, true, (41013/250000)⟩, ⟨469, true, (4907/25000)⟩, ⟨468, true, (3389/31250)⟩, ⟨456, true, (11951/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨679, true, (125771/1000000)⟩, ⟨69, true, (423521/1000000)⟩, ⟨67, true, (11573/62500)⟩, ⟨689, true, (171691/1000000)⟩, ⟨569, true, (41013/250000)⟩, ⟨469, true, (4907/25000)⟩, ⟨468, true, (3389/31250)⟩, ⟨456, true, (11951/100000)⟩, ⟨269, false, (80679/200000)⟩, ⟨69, false, (57677/100000)⟩, ⟨67, false, (314339/1000000)⟩, ⟨236, true, (121033/1000000)⟩, ⟨267, true, (42277/250000)⟩, ⟨579, true, (60219/500000)⟩, ⟨479, true, (151301/1000000)⟩, ⟨78, false, (500339/1000000)⟩, ⟨123, true, (303271/1000000)⟩, ⟨489, true, (78281/500000)⟩, ⟨26, true, (77839/500000)⟩, ⟨148, true, (51437/125000)⟩, ⟨146, true, (71709/200000)⟩, ⟨138, true, (346369/1000000)⟩, ⟨129, true, (331217/1000000)⟩, ⟨248, true, (143173/500000)⟩, ⟨18, true, (15699/40000)⟩, ⟨14, true, (166233/500000)⟩, ⟨29, true, (364893/1000000)⟩, ⟨46, true, (41153/250000)⟩, ⟨379, true, (155557/1000000)⟩, ⟨269, true, (58423/250000)⟩, ⟨38, true, (19197/125000)⟩, ⟨36, true, (159441/1000000)⟩, ⟨256, true, (138687/1000000)⟩, ⟨47, true, (73233/500000)⟩, ⟨149, true, (132891/1000000)⟩, ⟨127, true, (145217/1000000)⟩, ⟨156, true, (171713/500000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨156, false, (13208051503/20000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨349, false, (90724080239/125000000000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨15, false, (154930054231/250000000000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (147963/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨245, true, (47514215279/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨35, true, (147963/250000)⟩, ⟨24, true, (30800817049/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 30, 31, 33, 34, 35, 36, 39, 40, 41, 47, 48, 54, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [50, 59, 75, 35, 23, 19, 17], ⟨478, true, (113609/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [51, 60, 76, 36, 33, 37, 5], ⟨567, true, (91781/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [49, 7, 71, 75, 18, 81, 24], ⟨126, true, (172593/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [47, 63, 2, 68, 28, 27], ⟨17, true, (47299/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [48, 64, 3, 69, 78, 25], ⟨137, true, (67879/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [48, 67, 3, 69, 92, 45, 36], ⟨37, true, (126783/500000)⟩⟩, ⟨.polynomial 83, [39, 2, 71], ⟨14, true, (20879/62500)⟩⟩, ⟨.polynomial 52, [34, 91, 13], ⟨48, true, (18303/50000)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (18303/50000)⟩, ⟨14, true, (20879/62500)⟩, ⟨37, true, (126783/500000)⟩, ⟨137, true, (67879/500000)⟩, ⟨17, true, (47299/500000)⟩, ⟨126, true, (172593/500000)⟩, ⟨567, true, (91781/500000)⟩, ⟨478, true, (113609/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 53, [41, 91, 22], ⟨49, true, (390767/1000000)⟩⟩, ⟨.polynomial 54, [94, 92, 22], ⟨59, true, (153219/500000)⟩⟩, ⟨.polynomial 56, [12, 94, 68], ⟨78, true, (11599/31250)⟩⟩, ⟨.polynomial 57, [22, 89, 84], ⟨234, true, (307033/1000000)⟩⟩, ⟨.polynomial 1, [9, 88, 73], ⟨128, true, (265593/500000)⟩⟩, ⟨.polynomial 59, [89, 42, 16], ⟨289, true, (498383/1000000)⟩⟩, ⟨.polynomial 61, [9, 42, 73], ⟨139, true, (76863/200000)⟩⟩, ⟨.polynomial 64, [80, 14, 75], ⟨148, true, (206609/500000)⟩⟩]
def state22 : List Endpoint := [⟨148, true, (206609/500000)⟩, ⟨139, true, (76863/200000)⟩, ⟨289, true, (498383/1000000)⟩, ⟨128, true, (265593/500000)⟩, ⟨234, true, (307033/1000000)⟩, ⟨78, true, (11599/31250)⟩, ⟨59, true, (153219/500000)⟩, ⟨49, true, (390767/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [78, 75, 16], ⟨169, true, (311771/1000000)⟩⟩, ⟨.polynomial 68, [106, 99, 43, 47, 73], ⟨28, true, (14731/100000)⟩⟩, ⟨.polynomial 69, [85, 52, 84, 2, 57], ⟨489, true, (82987/500000)⟩⟩, ⟨.polynomial 84, [12, 79, 43, 84, 63], ⟨17, true, (47403/500000)⟩⟩, ⟨.polynomial 10, [99, 80, 7, 85, 64], ⟨127, true, (18491/125000)⟩⟩, ⟨.polynomial 11, [95, 84, 6, 89, 67], ⟨149, true, (27521/200000)⟩⟩, ⟨.polynomial 85, [40, 27, 23, 100, 30], ⟨46, true, (43347/250000)⟩⟩, ⟨.polynomial 86, [41, 81, 107, 35, 33], ⟨268, true, (9609/100000)⟩⟩]
def state23 : List Endpoint := [⟨268, true, (9609/100000)⟩, ⟨46, true, (43347/250000)⟩, ⟨149, true, (27521/200000)⟩, ⟨127, true, (18491/125000)⟩, ⟨17, true, (47403/500000)⟩, ⟨489, true, (82987/500000)⟩, ⟨28, true, (14731/100000)⟩, ⟨169, true, (311771/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨268, true, (9609/100000)⟩, ⟨46, true, (43347/250000)⟩, ⟨149, true, (27521/200000)⟩, ⟨127, true, (18491/125000)⟩, ⟨17, true, (47403/500000)⟩, ⟨489, true, (82987/500000)⟩, ⟨28, true, (14731/100000)⟩, ⟨169, true, (311771/1000000)⟩, ⟨148, true, (206609/500000)⟩, ⟨289, true, (498383/1000000)⟩, ⟨128, true, (265593/500000)⟩, ⟨234, true, (307033/1000000)⟩, ⟨78, true, (11599/31250)⟩, ⟨59, true, (153219/500000)⟩, ⟨49, true, (390767/1000000)⟩, ⟨48, true, (18303/50000)⟩, ⟨37, true, (126783/500000)⟩, ⟨137, true, (67879/500000)⟩, ⟨126, true, (172593/500000)⟩, ⟨478, true, (113609/500000)⟩, ⟨69, true, (423521/1000000)⟩, ⟨67, true, (11573/62500)⟩, ⟨469, true, (4907/25000)⟩, ⟨456, true, (11951/100000)⟩, ⟨269, false, (80679/200000)⟩, ⟨69, false, (57677/100000)⟩, ⟨236, true, (121033/1000000)⟩, ⟨78, false, (500339/1000000)⟩, ⟨123, true, (303271/1000000)⟩, ⟨146, true, (71709/200000)⟩, ⟨18, true, (15699/40000)⟩, ⟨29, true, (364893/1000000)⟩, ⟨269, true, (58423/250000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨15, false, (154930054231/250000000000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (147963/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨245, true, (47514215279/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨24, true, (30800817049/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 25, 26, 29, 31, 32, 33, 35, 39, 40, 44, 48, 50, 53, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 71, [26, 7, 18, 63, 24], ⟨136, true, (86561/500000)⟩⟩, ⟨.polynomial 73, [16, 53, 78, 20, 28], ⟨468, true, (55137/500000)⟩⟩, ⟨.polynomial 18, [16, 71, 78, 72, 53], ⟨479, true, (30497/200000)⟩⟩, ⟨.polynomial 87, [79, 12, 78, 72, 54], ⟨789, true, (115199/500000)⟩⟩, ⟨.polynomial 21, [59, 84, 81, 76, 34, 75, 49], ⟨16, true, (26077/125000)⟩⟩, ⟨.polynomial 25, [34, 74, 61, 75, 64, 37, 49], ⟨467, true, (11371/62500)⟩⟩, ⟨.polynomial 26, [65, 15, 60, 76, 14, 75, 50], ⟨478, true, (24059/100000)⟩⟩, ⟨.polynomial 27, [86, 24, 40, 43, 85, 75, 48], ⟨47, true, (29449/200000)⟩⟩]
def state24 : List Endpoint := [⟨47, true, (29449/200000)⟩, ⟨478, true, (24059/100000)⟩, ⟨467, true, (11371/62500)⟩, ⟨16, true, (26077/125000)⟩, ⟨789, true, (115199/500000)⟩, ⟨479, true, (30497/200000)⟩, ⟨468, true, (55137/500000)⟩, ⟨136, true, (86561/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [81, 7, 31, 36, 79, 73, 50], ⟨256, true, (144979/1000000)⟩⟩, ⟨.polynomial 28, [78, 39, 85, 19, 40, 63, 47], ⟨27, true, (189081/1000000)⟩⟩, ⟨.polynomial 30, [79, 87, 86, 10, 41, 62, 47], ⟨689, true, (34893/200000)⟩⟩, ⟨.polynomial 78, [92, 0, 85, 31, 17, 74, 35], ⟨38, true, (85911/500000)⟩⟩, ⟨.polynomial 31, [23, 19, 84, 75, 40, 34, 54], ⟨269, true, (246647/1000000)⟩⟩, ⟨.polynomial 79, [24, 66, 81, 82, 41, 10, 59], ⟨379, true, (162667/1000000)⟩⟩, ⟨.polynomial 34, [4, 65, 83], ⟨79, false, (24903/125000)⟩⟩, ⟨.polynomial 34, [5, 91, 84], ⟨29, true, (375081/1000000)⟩⟩]
def state25 : List Endpoint := [⟨29, true, (375081/1000000)⟩, ⟨79, false, (24903/125000)⟩, ⟨379, true, (162667/1000000)⟩, ⟨269, true, (246647/1000000)⟩, ⟨38, true, (85911/500000)⟩, ⟨689, true, (34893/200000)⟩, ⟨27, true, (189081/1000000)⟩, ⟨256, true, (144979/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 88, [32, 92, 2], ⟨39, true, (509233/1000000)⟩⟩, ⟨.polynomial 80, [9, 21, 76], ⟨14, true, (335051/1000000)⟩⟩, ⟨.polynomial 35, [19, 95, 16], ⟨48, true, (188331/500000)⟩⟩, ⟨.polynomial 36, [11, 95, 16], ⟨49, true, (39273/100000)⟩⟩, ⟨.polynomial 89, [98, 24, 78], ⟨15, true, (140403/500000)⟩⟩, ⟨.polynomial 37, [16, 98, 76], ⟨18, true, (49327/125000)⟩⟩, ⟨.polynomial 81, [56, 49, 76], ⟨18, false, (347557/500000)⟩⟩, ⟨.polynomial 90, [35, 99, 19], ⟨89, true, (347283/500000)⟩⟩]
def state26 : List Endpoint := [⟨89, true, (347283/500000)⟩, ⟨18, false, (347557/500000)⟩, ⟨18, true, (49327/125000)⟩, ⟨15, true, (140403/500000)⟩, ⟨49, true, (39273/100000)⟩, ⟨48, true, (188331/500000)⟩, ⟨14, true, (335051/1000000)⟩, ⟨39, true, (509233/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 91, [42, 24, 79], ⟨128, true, (133569/250000)⟩⟩, ⟨.polynomial 41, [28, 94, 78], ⟨129, true, (41741/125000)⟩⟩, ⟨.polynomial 42, [26, 13, 15], ⟨289, true, (258601/500000)⟩⟩, ⟨.polynomial 92, [69, 94, 26], ⟨146, false, (295237/500000)⟩⟩, ⟨.polynomial 43, [27, 92, 83], ⟨138, true, (179561/500000)⟩⟩, ⟨.polynomial 45, [88, 23, 85], ⟨146, true, (5749/15625)⟩⟩, ⟨.polynomial 46, [89, 23, 84], ⟨148, true, (42659/100000)⟩⟩, ⟨.polynomial 47, [15, 56], ⟨26, true, (163609/1000000)⟩⟩]
def state27 : List Endpoint := [⟨26, true, (163609/1000000)⟩, ⟨148, true, (42659/100000)⟩, ⟨146, true, (5749/15625)⟩, ⟨138, true, (179561/500000)⟩, ⟨146, false, (295237/500000)⟩, ⟨289, true, (258601/500000)⟩, ⟨129, true, (41741/125000)⟩, ⟨128, true, (133569/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [43], ⟨123, true, (307033/1000000)⟩⟩, ⟨.polynomial 50, [12], ⟨13, true, (140403/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [85, 103, 110, 24, 40, 81], ⟨78, false, (99359/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [86, 104, 111, 25, 15, 105], ⟨479, true, (4777/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [87, 105, 112, 26, 56, 23], ⟨679, true, (129493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [88, 106, 113, 27, 13, 10], ⟨789, true, (234143/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [87, 97, 42, 30, 51, 98, 95], ⟨579, true, (120851/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [87, 97, 43, 117, 7, 30, 57], ⟨267, true, (177819/1000000)⟩⟩]
def state28 : List Endpoint := [⟨267, true, (177819/1000000)⟩, ⟨579, true, (120851/1000000)⟩, ⟨789, true, (234143/1000000)⟩, ⟨679, true, (129493/1000000)⟩, ⟨479, true, (4777/31250)⟩, ⟨78, false, (99359/200000)⟩, ⟨13, true, (140403/500000)⟩, ⟨123, true, (307033/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨267, true, (177819/1000000)⟩, ⟨579, true, (120851/1000000)⟩, ⟨789, true, (234143/1000000)⟩, ⟨679, true, (129493/1000000)⟩, ⟨479, true, (4777/31250)⟩, ⟨78, false, (99359/200000)⟩, ⟨13, true, (140403/500000)⟩, ⟨123, true, (307033/1000000)⟩, ⟨26, true, (163609/1000000)⟩, ⟨148, true, (42659/100000)⟩, ⟨146, true, (5749/15625)⟩, ⟨138, true, (179561/500000)⟩, ⟨146, false, (295237/500000)⟩, ⟨289, true, (258601/500000)⟩, ⟨129, true, (41741/125000)⟩, ⟨128, true, (133569/250000)⟩, ⟨89, true, (347283/500000)⟩, ⟨18, false, (347557/500000)⟩, ⟨18, true, (49327/125000)⟩, ⟨49, true, (39273/100000)⟩, ⟨48, true, (188331/500000)⟩, ⟨14, true, (335051/1000000)⟩, ⟨39, true, (509233/1000000)⟩, ⟨29, true, (375081/1000000)⟩, ⟨79, false, (24903/125000)⟩, ⟨379, true, (162667/1000000)⟩, ⟨269, true, (246647/1000000)⟩, ⟨38, true, (85911/500000)⟩, ⟨689, true, (34893/200000)⟩, ⟨27, true, (189081/1000000)⟩, ⟨47, true, (29449/200000)⟩, ⟨478, true, (24059/100000)⟩, ⟨467, true, (11371/62500)⟩, ⟨16, true, (26077/125000)⟩, ⟨268, true, (9609/100000)⟩, ⟨46, true, (43347/250000)⟩, ⟨149, true, (27521/200000)⟩, ⟨489, true, (82987/500000)⟩, ⟨78, true, (11599/31250)⟩, ⟨67, true, (11573/62500)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨15, false, (154930054231/250000000000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (147963/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨245, true, (47514215279/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 40, 41, 42, 45, 52, 61, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 121] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [17, 61, 82, 33, 85, 7, 80], ⟨236, true, (24327/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,7, false⟩, [6, 59, 83, 40, 6], ⟨67, false, (62159/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [7, 60, 84, 41, 26, 55], ⟨69, false, (57287/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [8, 61, 85, 42, 26, 78, 52], ⟨269, false, (199409/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 62, 86, 43, 88, 44, 71], ⟨456, true, (119699/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [10, 63, 87, 44, 25, 36], ⟨468, true, (115549/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [11, 64, 88, 45, 25, 10, 43], ⟨469, true, (202653/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [58, 1, 41, 84, 36, 37, 45], ⟨67, true, (193613/1000000)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (193613/1000000)⟩, ⟨469, true, (202653/1000000)⟩, ⟨468, true, (115549/1000000)⟩, ⟨456, true, (119699/1000000)⟩, ⟨269, false, (199409/500000)⟩, ⟨69, false, (57287/100000)⟩, ⟨67, false, (62159/200000)⟩, ⟨236, true, (24327/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [59, 2, 42, 85, 31, 27, 24], ⟨69, true, (215919/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [55, 37, 78, 79, 16, 24, 23], ⟨126, true, (348409/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [22, 72, 42, 75, 88, 0], ⟨127, true, (468/3125)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [56, 71, 42, 76, 32, 29], ⟨17, true, (47607/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [57, 72, 43, 77, 86, 23], ⟨137, true, (68711/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [57, 15, 72, 73, 19, 40, 35], ⟨37, true, (65399/250000)⟩⟩, ⟨.polynomial 93, [0, 95, 39], ⟨39, true, (517263/1000000)⟩⟩, ⟨.polynomial 83, [45, 3, 80], ⟨14, true, (335459/1000000)⟩⟩]
def state30 : List Endpoint := [⟨14, true, (335459/1000000)⟩, ⟨39, true, (517263/1000000)⟩, ⟨37, true, (65399/250000)⟩, ⟨137, true, (68711/500000)⟩, ⟨17, true, (47607/500000)⟩, ⟨127, true, (468/3125)⟩, ⟨126, true, (348409/1000000)⟩, ⟨69, true, (215919/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 52, [51, 98, 10], ⟨48, true, (381937/1000000)⟩⟩, ⟨.polynomial 53, [47, 98, 21], ⟨49, true, (393109/1000000)⟩⟩, ⟨.polynomial 54, [101, 99, 19], ⟨59, true, (306851/1000000)⟩⟩, ⟨.polynomial 56, [11, 101, 77], ⟨78, true, (379613/1000000)⟩⟩, ⟨.polynomial 94, [0, 101, 22], ⟨89, true, (176689/250000)⟩⟩, ⟨.polynomial 57, [20, 98, 94], ⟨234, true, (61527/200000)⟩⟩, ⟨.polynomial 1, [12, 56, 83], ⟨128, true, (537499/1000000)⟩⟩, ⟨.polynomial 58, [12, 98, 82], ⟨129, true, (4197/12500)⟩⟩]
def state31 : List Endpoint := [⟨129, true, (4197/12500)⟩, ⟨128, true, (537499/1000000)⟩, ⟨234, true, (61527/200000)⟩, ⟨89, true, (176689/250000)⟩, ⟨78, true, (379613/1000000)⟩, ⟨59, true, (306851/1000000)⟩, ⟨49, true, (393109/1000000)⟩, ⟨48, true, (381937/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 61, [11, 49, 83], ⟨139, true, (393089/1000000)⟩⟩, ⟨.polynomial 67, [87, 84, 28], ⟨169, true, (315493/1000000)⟩⟩, ⟨.polynomial 68, [111, 5, 49, 53, 82], ⟨28, true, (159031/1000000)⟩⟩, ⟨.polynomial 69, [94, 63, 93, 36, 69], ⟨489, true, (171471/1000000)⟩⟩, ⟨.polynomial 84, [12, 88, 46, 93, 73], ⟨17, true, (23817/250000)⟩⟩, ⟨.polynomial 11, [103, 92, 4, 97, 76], ⟨149, true, (34763/250000)⟩⟩, ⟨.polynomial 85, [38, 23, 21, 107, 26], ⟨46, true, (36767/200000)⟩⟩, ⟨.polynomial 86, [39, 89, 113, 31, 29], ⟨268, true, (51083/500000)⟩⟩]
def state32 : List Endpoint := [⟨268, true, (51083/500000)⟩, ⟨46, true, (36767/200000)⟩, ⟨149, true, (34763/250000)⟩, ⟨17, true, (23817/250000)⟩, ⟨489, true, (171471/1000000)⟩, ⟨28, true, (159031/1000000)⟩, ⟨169, true, (315493/1000000)⟩, ⟨139, true, (393089/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨268, true, (51083/500000)⟩, ⟨46, true, (36767/200000)⟩, ⟨149, true, (34763/250000)⟩, ⟨17, true, (23817/250000)⟩, ⟨489, true, (171471/1000000)⟩, ⟨28, true, (159031/1000000)⟩, ⟨169, true, (315493/1000000)⟩, ⟨139, true, (393089/1000000)⟩, ⟨129, true, (4197/12500)⟩, ⟨128, true, (537499/1000000)⟩, ⟨234, true, (61527/200000)⟩, ⟨89, true, (176689/250000)⟩, ⟨78, true, (379613/1000000)⟩, ⟨59, true, (306851/1000000)⟩, ⟨49, true, (393109/1000000)⟩, ⟨48, true, (381937/1000000)⟩, ⟨39, true, (517263/1000000)⟩, ⟨137, true, (68711/500000)⟩, ⟨126, true, (348409/1000000)⟩, ⟨69, true, (215919/500000)⟩, ⟨67, true, (193613/1000000)⟩, ⟨469, true, (202653/1000000)⟩, ⟨456, true, (119699/1000000)⟩, ⟨269, false, (199409/500000)⟩, ⟨69, false, (57287/100000)⟩, ⟨236, true, (24327/200000)⟩, ⟨78, false, (99359/200000)⟩, ⟨13, true, (140403/500000)⟩, ⟨123, true, (307033/1000000)⟩, ⟨148, true, (42659/100000)⟩, ⟨146, true, (5749/15625)⟩, ⟨289, true, (258601/500000)⟩, ⟨18, true, (49327/125000)⟩, ⟨29, true, (375081/1000000)⟩, ⟨269, true, (246647/1000000)⟩, ⟨478, true, (24059/100000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨15, false, (154930054231/250000000000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (147963/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨245, true, (47514215279/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 22, 23, 24, 25, 27, 28, 29, 31, 37, 38, 39, 41, 42, 45, 50, 55, 58, 63, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 71, [25, 6, 18, 65, 23], ⟨136, true, (88733/500000)⟩⟩, ⟨.polynomial 73, [16, 55, 79, 36, 27], ⟨468, true, (116537/1000000)⟩⟩, ⟨.polynomial 18, [16, 73, 79, 74, 55], ⟨479, true, (76469/500000)⟩⟩, ⟨.polynomial 87, [80, 34, 14, 74, 56], ⟨789, true, (236499/1000000)⟩⟩, ⟨.polynomial 25, [34, 75, 62, 76, 65, 38, 50], ⟨467, true, (4651/25000)⟩⟩, ⟨.polynomial 26, [66, 36, 61, 77, 34, 76, 51], ⟨478, true, (123251/500000)⟩⟩, ⟨.polynomial 27, [86, 23, 42, 33, 85, 76, 49], ⟨47, true, (29579/200000)⟩⟩, ⟨.polynomial 75, [82, 6, 29, 35, 80, 74, 51], ⟨256, true, (18317/125000)⟩⟩]
def state33 : List Endpoint := [⟨256, true, (18317/125000)⟩, ⟨47, true, (29579/200000)⟩, ⟨478, true, (123251/500000)⟩, ⟨467, true, (4651/25000)⟩, ⟨789, true, (236499/1000000)⟩, ⟨479, true, (76469/500000)⟩, ⟨468, true, (116537/1000000)⟩, ⟨136, true, (88733/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 76, [13, 73, 19, 33, 41, 74, 53], ⟨36, true, (174441/1000000)⟩⟩, ⟨.polynomial 95, [66, 25, 87, 16, 41, 74, 51], ⟨16, true, (13279/62500)⟩⟩, ⟨.polynomial 28, [81, 42, 87, 19, 43, 66, 50], ⟨27, true, (23977/125000)⟩⟩, ⟨.polynomial 30, [82, 89, 88, 11, 44, 65, 50], ⟨689, true, (179587/1000000)⟩⟩, ⟨.polynomial 78, [93, 0, 88, 31, 17, 77, 35], ⟨38, true, (179661/1000000)⟩⟩, ⟨.polynomial 31, [23, 19, 87, 78, 41, 34, 57], ⟨269, true, (251349/1000000)⟩⟩, ⟨.polynomial 79, [24, 69, 84, 85, 42, 11, 62], ⟨379, true, (40891/250000)⟩⟩, ⟨.polynomial 34, [4, 68, 86], ⟨79, false, (196489/1000000)⟩⟩]
def state34 : List Endpoint := [⟨79, false, (196489/1000000)⟩, ⟨379, true, (40891/250000)⟩, ⟨269, true, (251349/1000000)⟩, ⟨38, true, (179661/1000000)⟩, ⟨689, true, (179587/1000000)⟩, ⟨27, true, (23977/125000)⟩, ⟨16, true, (13279/62500)⟩, ⟨36, true, (174441/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 34, [5, 93, 87], ⟨29, true, (47227/125000)⟩⟩, ⟨.polynomial 80, [10, 20, 78], ⟨14, true, (336163/1000000)⟩⟩, ⟨.polynomial 35, [19, 96, 16], ⟨48, true, (98343/250000)⟩⟩, ⟨.polynomial 36, [12, 96, 16], ⟨49, true, (393833/1000000)⟩⟩, ⟨.polynomial 89, [99, 23, 80], ⟨15, true, (70317/250000)⟩⟩, ⟨.polynomial 37, [11, 99, 78], ⟨18, true, (6226/15625)⟩⟩, ⟨.polynomial 81, [59, 48, 78], ⟨18, false, (69157/100000)⟩⟩, ⟨.polynomial 90, [35, 100, 19], ⟨89, true, (88639/125000)⟩⟩]
def state35 : List Endpoint := [⟨89, true, (88639/125000)⟩, ⟨18, false, (69157/100000)⟩, ⟨18, true, (6226/15625)⟩, ⟨15, true, (70317/250000)⟩, ⟨49, true, (393833/1000000)⟩, ⟨48, true, (98343/250000)⟩, ⟨14, true, (336163/1000000)⟩, ⟨29, true, (47227/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 91, [42, 24, 81], ⟨128, true, (21743/40000)⟩⟩, ⟨.polynomial 42, [25, 11, 13], ⟨289, true, (266551/500000)⟩⟩, ⟨.polynomial 92, [70, 95, 25], ⟨146, false, (58613/100000)⟩⟩, ⟨.polynomial 45, [88, 22, 85], ⟨146, true, (9301/25000)⟩⟩, ⟨.polynomial 46, [89, 22, 84], ⟨148, true, (216251/500000)⟩⟩, ⟨.polynomial 47, [12, 53], ⟨26, true, (83121/500000)⟩⟩, ⟨.polynomial 49, [40], ⟨123, true, (61527/200000)⟩⟩, ⟨.polynomial 50, [10], ⟨13, true, (70317/250000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (70317/250000)⟩, ⟨123, true, (61527/200000)⟩, ⟨26, true, (83121/500000)⟩, ⟨148, true, (216251/500000)⟩, ⟨146, true, (9301/25000)⟩, ⟨146, false, (58613/100000)⟩, ⟨289, true, (266551/500000)⟩, ⟨128, true, (21743/40000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [85, 103, 109, 21, 37, 81], ⟨78, false, (494531/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [86, 104, 110, 22, 24, 58, 98], ⟨367, true, (114269/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [87, 105, 111, 23, 14, 106], ⟨479, true, (76539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [88, 106, 112, 24, 54, 21], ⟨679, true, (16501/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [89, 107, 113, 25, 12, 10], ⟨789, true, (120013/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [88, 98, 40, 30, 50, 99, 96], ⟨579, true, (24181/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [88, 98, 41, 117, 8, 30, 56], ⟨267, true, (179787/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [16, 96, 117, 29, 120, 8, 115], ⟨236, true, (121863/1000000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (121863/1000000)⟩, ⟨267, true, (179787/1000000)⟩, ⟨579, true, (24181/200000)⟩, ⟨789, true, (120013/500000)⟩, ⟨679, true, (16501/125000)⟩, ⟨479, true, (76539/500000)⟩, ⟨367, true, (114269/1000000)⟩, ⟨78, false, (494531/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨236, true, (121863/1000000)⟩, ⟨267, true, (179787/1000000)⟩, ⟨579, true, (24181/200000)⟩, ⟨789, true, (120013/500000)⟩, ⟨679, true, (16501/125000)⟩, ⟨479, true, (76539/500000)⟩, ⟨367, true, (114269/1000000)⟩, ⟨78, false, (494531/1000000)⟩, ⟨13, true, (70317/250000)⟩, ⟨123, true, (61527/200000)⟩, ⟨26, true, (83121/500000)⟩, ⟨148, true, (216251/500000)⟩, ⟨146, true, (9301/25000)⟩, ⟨146, false, (58613/100000)⟩, ⟨289, true, (266551/500000)⟩, ⟨128, true, (21743/40000)⟩, ⟨89, true, (88639/125000)⟩, ⟨18, true, (6226/15625)⟩, ⟨49, true, (393833/1000000)⟩, ⟨48, true, (98343/250000)⟩, ⟨14, true, (336163/1000000)⟩, ⟨29, true, (47227/125000)⟩, ⟨79, false, (196489/1000000)⟩, ⟨379, true, (40891/250000)⟩, ⟨269, true, (251349/1000000)⟩, ⟨38, true, (179661/1000000)⟩, ⟨689, true, (179587/1000000)⟩, ⟨27, true, (23977/125000)⟩, ⟨47, true, (29579/200000)⟩, ⟨478, true, (123251/500000)⟩, ⟨467, true, (4651/25000)⟩, ⟨136, true, (88733/500000)⟩, ⟨268, true, (51083/500000)⟩, ⟨46, true, (36767/200000)⟩, ⟨149, true, (34763/250000)⟩, ⟨489, true, (171471/1000000)⟩, ⟨129, true, (4197/12500)⟩, ⟨78, true, (379613/1000000)⟩, ⟨67, true, (193613/1000000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 39, 40, 41, 42, 44, 48, 52, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,7, false⟩, [7, 56, 78, 38, 7], ⟨67, false, (308531/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [8, 57, 79, 39, 23, 53], ⟨69, false, (571059/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [9, 58, 80, 40, 23, 74, 50], ⟨269, false, (39657/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [10, 59, 81, 41, 22, 32], ⟨468, true, (30083/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [11, 60, 82, 42, 22, 9, 39], ⟨469, true, (102777/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [55, 1, 37, 79, 32, 33, 42], ⟨67, true, (49097/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [56, 2, 38, 80, 27, 24, 22], ⟨69, true, (8729/20000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [52, 33, 74, 75, 16, 22, 43], ⟨126, true, (350627/1000000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (350627/1000000)⟩, ⟨69, true, (8729/20000)⟩, ⟨67, true, (49097/250000)⟩, ⟨469, true, (102777/500000)⟩, ⟨468, true, (30083/250000)⟩, ⟨269, false, (39657/100000)⟩, ⟨69, false, (571059/1000000)⟩, ⟨67, false, (308531/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [21, 68, 38, 71, 83, 0], ⟨127, true, (151221/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [22, 69, 39, 72, 80, 40], ⟨137, true, (138273/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [54, 68, 39, 73, 30, 27], ⟨17, true, (47931/500000)⟩⟩, ⟨.polynomial 83, [39, 0, 74], ⟨14, true, (336757/1000000)⟩⟩, ⟨.polynomial 52, [45, 90, 8], ⟨48, true, (397167/1000000)⟩⟩, ⟨.polynomial 53, [41, 90, 18], ⟨49, true, (393973/1000000)⟩⟩, ⟨.polynomial 54, [93, 91, 16], ⟨59, true, (61381/200000)⟩⟩, ⟨.polynomial 56, [9, 93, 71], ⟨78, true, (95597/250000)⟩⟩]
def state39 : List Endpoint := [⟨78, true, (95597/250000)⟩, ⟨59, true, (61381/200000)⟩, ⟨49, true, (393973/1000000)⟩, ⟨48, true, (397167/1000000)⟩, ⟨14, true, (336757/1000000)⟩, ⟨17, true, (47931/500000)⟩, ⟨137, true, (138273/1000000)⟩, ⟨127, true, (151221/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 96, [68, 94, 9], ⟨689, false, (40831/125000)⟩⟩, ⟨.polynomial 94, [1, 94, 20], ⟨89, true, (357707/500000)⟩⟩, ⟨.polynomial 57, [18, 92, 88], ⟨234, true, (307863/1000000)⟩⟩, ⟨.polynomial 1, [11, 51, 78], ⟨128, true, (545793/1000000)⟩⟩, ⟨.polynomial 58, [11, 92, 77], ⟨129, true, (337221/1000000)⟩⟩, ⟨.polynomial 61, [11, 44, 78], ⟨139, true, (394837/1000000)⟩⟩, ⟨.polynomial 67, [82, 79, 26], ⟨169, true, (39751/125000)⟩⟩, ⟨.polynomial 68, [104, 5, 44, 48, 77], ⟨28, true, (164207/1000000)⟩⟩]
def state40 : List Endpoint := [⟨28, true, (164207/1000000)⟩, ⟨169, true, (39751/125000)⟩, ⟨139, true, (394837/1000000)⟩, ⟨129, true, (337221/1000000)⟩, ⟨128, true, (545793/1000000)⟩, ⟨234, true, (307863/1000000)⟩, ⟨89, true, (357707/500000)⟩, ⟨689, false, (40831/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 69, [89, 58, 88, 35, 65], ⟨489, true, (173707/1000000)⟩⟩, ⟨.polynomial 84, [13, 83, 42, 88, 69], ⟨17, true, (95939/1000000)⟩⟩, ⟨.polynomial 11, [97, 87, 4, 92, 72], ⟨149, true, (6967/50000)⟩⟩, ⟨.polynomial 85, [37, 22, 20, 101, 24], ⟨46, true, (4713/25000)⟩⟩, ⟨.polynomial 86, [38, 84, 106, 29, 27], ⟨268, true, (52151/500000)⟩⟩, ⟨.polynomial 97, [107, 6, 22, 88, 12], ⟨16, true, (214801/1000000)⟩⟩, ⟨.polynomial 71, [30, 7, 22, 97, 27], ⟨136, true, (179947/1000000)⟩⟩, ⟨.polynomial 73, [18, 87, 109, 60, 38], ⟨468, true, (60523/500000)⟩⟩]
def state41 : List Endpoint := [⟨468, true, (60523/500000)⟩, ⟨136, true, (179947/1000000)⟩, ⟨16, true, (214801/1000000)⟩, ⟨268, true, (52151/500000)⟩, ⟨46, true, (4713/25000)⟩, ⟨149, true, (6967/50000)⟩, ⟨17, true, (95939/1000000)⟩, ⟨489, true, (173707/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨468, true, (60523/500000)⟩, ⟨136, true, (179947/1000000)⟩, ⟨16, true, (214801/1000000)⟩, ⟨268, true, (52151/500000)⟩, ⟨46, true, (4713/25000)⟩, ⟨149, true, (6967/50000)⟩, ⟨17, true, (95939/1000000)⟩, ⟨489, true, (173707/1000000)⟩, ⟨28, true, (164207/1000000)⟩, ⟨169, true, (39751/125000)⟩, ⟨129, true, (337221/1000000)⟩, ⟨128, true, (545793/1000000)⟩, ⟨234, true, (307863/1000000)⟩, ⟨89, true, (357707/500000)⟩, ⟨78, true, (95597/250000)⟩, ⟨59, true, (61381/200000)⟩, ⟨49, true, (393973/1000000)⟩, ⟨137, true, (138273/1000000)⟩, ⟨126, true, (350627/1000000)⟩, ⟨69, true, (8729/20000)⟩, ⟨67, true, (49097/250000)⟩, ⟨469, true, (102777/500000)⟩, ⟨269, false, (39657/100000)⟩, ⟨69, false, (571059/1000000)⟩, ⟨236, true, (121863/1000000)⟩, ⟨367, true, (114269/1000000)⟩, ⟨78, false, (494531/1000000)⟩, ⟨13, true, (70317/250000)⟩, ⟨123, true, (61527/200000)⟩, ⟨148, true, (216251/500000)⟩, ⟨146, true, (9301/25000)⟩, ⟨289, true, (266551/500000)⟩, ⟨18, true, (6226/15625)⟩, ⟨29, true, (47227/125000)⟩, ⟨269, true, (251349/1000000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 22, 24, 25, 26, 27, 29, 30, 32, 38, 39, 40, 41, 43, 44, 46, 49, 53, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 18, [16, 68, 73, 69, 51], ⟨479, true, (30621/200000)⟩⟩, ⟨.polynomial 87, [74, 32, 14, 69, 52], ⟨789, true, (60311/250000)⟩⟩, ⟨.polynomial 25, [32, 70, 58, 71, 61, 36, 47], ⟨467, true, (93829/500000)⟩⟩, ⟨.polynomial 26, [62, 34, 57, 72, 32, 71, 48], ⟨478, true, (62627/250000)⟩⟩, ⟨.polynomial 27, [80, 21, 39, 31, 79, 71, 46], ⟨47, true, (74079/500000)⟩⟩, ⟨.polynomial 76, [13, 68, 18, 29, 38, 69, 49], ⟨36, true, (176951/1000000)⟩⟩, ⟨.polynomial 28, [74, 38, 79, 17, 39, 60, 45], ⟨27, true, (193999/1000000)⟩⟩, ⟨.polynomial 98, [19, 63, 78, 32, 35, 4, 50], ⟨267, true, (2831/15625)⟩⟩]
def state42 : List Endpoint := [⟨267, true, (2831/15625)⟩, ⟨27, true, (193999/1000000)⟩, ⟨36, true, (176951/1000000)⟩, ⟨47, true, (74079/500000)⟩, ⟨478, true, (62627/250000)⟩, ⟨467, true, (93829/500000)⟩, ⟨789, true, (60311/250000)⟩, ⟨479, true, (30621/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 30, [76, 82, 81, 11, 41, 60, 46], ⟨689, true, (181121/1000000)⟩⟩, ⟨.polynomial 78, [86, 0, 81, 28, 17, 72, 31], ⟨38, true, (36667/200000)⟩⟩, ⟨.polynomial 31, [22, 19, 81, 73, 38, 31, 53], ⟨269, true, (253521/1000000)⟩⟩, ⟨.polynomial 79, [23, 64, 78, 79, 39, 10, 58], ⟨379, true, (163757/1000000)⟩⟩, ⟨.polynomial 34, [5, 63, 80], ⟨79, false, (97153/500000)⟩⟩, ⟨.polynomial 34, [6, 86, 81], ⟨29, true, (379999/1000000)⟩⟩, ⟨.polynomial 80, [9, 20, 73], ⟨14, true, (337097/1000000)⟩⟩, ⟨.polynomial 35, [19, 89, 15], ⟨48, true, (201283/500000)⟩⟩]
def state43 : List Endpoint := [⟨48, true, (201283/500000)⟩, ⟨14, true, (337097/1000000)⟩, ⟨29, true, (379999/1000000)⟩, ⟨79, false, (97153/500000)⟩, ⟨379, true, (163757/1000000)⟩, ⟨269, true, (253521/1000000)⟩, ⟨38, true, (36667/200000)⟩, ⟨689, true, (181121/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 36, [11, 89, 15], ⟨49, true, (394263/1000000)⟩⟩, ⟨.polynomial 89, [92, 23, 75], ⟨15, true, (281939/1000000)⟩⟩, ⟨.polynomial 37, [20, 92, 73], ⟨18, true, (400801/1000000)⟩⟩, ⟨.polynomial 81, [55, 45, 73], ⟨18, false, (344653/500000)⟩⟩, ⟨.polynomial 90, [34, 93, 18], ⟨89, true, (89579/125000)⟩⟩, ⟨.polynomial 91, [39, 24, 76], ⟨128, true, (547929/1000000)⟩⟩, ⟨.polynomial 42, [25, 11, 13], ⟨289, true, (8421/15625)⟩⟩, ⟨.polynomial 92, [66, 89, 24], ⟨146, false, (583649/1000000)⟩⟩]
def state44 : List Endpoint := [⟨146, false, (583649/1000000)⟩, ⟨289, true, (8421/15625)⟩, ⟨128, true, (547929/1000000)⟩, ⟨89, true, (89579/125000)⟩, ⟨18, false, (344653/500000)⟩, ⟨18, true, (400801/1000000)⟩, ⟨15, true, (281939/1000000)⟩, ⟨49, true, (394263/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [83, 21, 80], ⟨146, true, (186829/500000)⟩⟩, ⟨.polynomial 46, [84, 21, 79], ⟨148, true, (109127/250000)⟩⟩, ⟨.polynomial 47, [12, 49], ⟨26, true, (1343/8000)⟩⟩, ⟨.polynomial 49, [39], ⟨123, true, (307863/1000000)⟩⟩, ⟨.polynomial 50, [10], ⟨13, true, (281939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [80, 97, 102, 22, 37, 77], ⟨78, false, (49353/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [81, 98, 103, 23, 24, 54, 93], ⟨367, true, (57399/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [82, 99, 104, 24, 14, 100], ⟨479, true, (153161/1000000)⟩⟩]
def state45 : List Endpoint := [⟨479, true, (153161/1000000)⟩, ⟨367, true, (57399/500000)⟩, ⟨78, false, (49353/100000)⟩, ⟨13, true, (281939/1000000)⟩, ⟨123, true, (307863/1000000)⟩, ⟨26, true, (1343/8000)⟩, ⟨148, true, (109127/250000)⟩, ⟨146, true, (186829/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [83, 100, 105, 25, 51, 21], ⟨679, true, (133319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [84, 101, 106, 26, 12, 10], ⟨789, true, (15163/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [83, 93, 40, 29, 49, 94, 91], ⟨579, true, (7557/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [15, 90, 109, 37, 112, 7, 107], ⟨236, true, (30497/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,7, false⟩, [6, 88, 110, 56, 6], ⟨67, false, (30753/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [7, 89, 111, 57, 24, 85], ⟨69, false, (57007/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [8, 90, 112, 58, 24, 106, 82], ⟨269, false, (197693/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [9, 91, 113, 59, 23, 35], ⟨468, true, (15383/125000)⟩⟩]
def state46 : List Endpoint := [⟨468, true, (15383/125000)⟩, ⟨269, false, (197693/500000)⟩, ⟨69, false, (57007/100000)⟩, ⟨67, false, (30753/100000)⟩, ⟨236, true, (30497/250000)⟩, ⟨579, true, (7557/62500)⟩, ⟨789, true, (15163/62500)⟩, ⟨679, true, (133319/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨468, true, (15383/125000)⟩, ⟨269, false, (197693/500000)⟩, ⟨69, false, (57007/100000)⟩, ⟨67, false, (30753/100000)⟩, ⟨236, true, (30497/250000)⟩, ⟨579, true, (7557/62500)⟩, ⟨789, true, (15163/62500)⟩, ⟨679, true, (133319/1000000)⟩, ⟨479, true, (153161/1000000)⟩, ⟨367, true, (57399/500000)⟩, ⟨78, false, (49353/100000)⟩, ⟨13, true, (281939/1000000)⟩, ⟨123, true, (307863/1000000)⟩, ⟨26, true, (1343/8000)⟩, ⟨148, true, (109127/250000)⟩, ⟨146, true, (186829/500000)⟩, ⟨146, false, (583649/1000000)⟩, ⟨289, true, (8421/15625)⟩, ⟨128, true, (547929/1000000)⟩, ⟨89, true, (89579/125000)⟩, ⟨18, true, (400801/1000000)⟩, ⟨49, true, (394263/1000000)⟩, ⟨14, true, (337097/1000000)⟩, ⟨29, true, (379999/1000000)⟩, ⟨379, true, (163757/1000000)⟩, ⟨269, true, (253521/1000000)⟩, ⟨38, true, (36667/200000)⟩, ⟨689, true, (181121/1000000)⟩, ⟨267, true, (2831/15625)⟩, ⟨27, true, (193999/1000000)⟩, ⟨47, true, (74079/500000)⟩, ⟨478, true, (62627/250000)⟩, ⟨467, true, (93829/500000)⟩, ⟨136, true, (179947/1000000)⟩, ⟨268, true, (52151/500000)⟩, ⟨46, true, (4713/25000)⟩, ⟨149, true, (6967/50000)⟩, ⟨489, true, (173707/1000000)⟩, ⟨129, true, (337221/1000000)⟩, ⟨78, true, (95597/250000)⟩, ⟨67, true, (49097/250000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 41, 43, 44, 45, 47, 50, 54, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [10, 58, 80, 40, 21, 8, 37], ⟨469, true, (206769/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [53, 1, 35, 77, 30, 31, 40], ⟨67, true, (197717/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [54, 2, 36, 78, 25, 23, 21], ⟨69, true, (439261/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [50, 30, 72, 73, 15, 21, 41], ⟨126, true, (21983/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [20, 66, 36, 69, 81, 0], ⟨127, true, (3801/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [21, 67, 37, 70, 78, 38], ⟨137, true, (17407/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [52, 66, 37, 71, 28, 26], ⟨17, true, (3009/31250)⟩⟩, ⟨.polynomial 83, [37, 0, 72], ⟨14, true, (168723/500000)⟩⟩]
def state47 : List Endpoint := [⟨14, true, (168723/500000)⟩, ⟨17, true, (3009/31250)⟩, ⟨137, true, (17407/125000)⟩, ⟨127, true, (3801/25000)⟩, ⟨126, true, (21983/62500)⟩, ⟨69, true, (439261/1000000)⟩, ⟨67, true, (197717/1000000)⟩, ⟨469, true, (206769/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 52, [43, 88, 8], ⟨48, true, (50573/125000)⟩⟩, ⟨.polynomial 53, [39, 88, 17], ⟨49, true, (394319/1000000)⟩⟩, ⟨.polynomial 54, [91, 89, 15], ⟨59, true, (9591/31250)⟩⟩, ⟨.polynomial 56, [9, 91, 69], ⟨78, true, (383717/1000000)⟩⟩, ⟨.polynomial 96, [66, 92, 9], ⟨689, false, (323837/1000000)⟩⟩, ⟨.polynomial 94, [1, 92, 19], ⟨89, true, (28773/40000)⟩⟩, ⟨.polynomial 57, [18, 90, 86], ⟨234, true, (76997/250000)⟩⟩, ⟨.polynomial 1, [11, 49, 76], ⟨128, true, (54903/100000)⟩⟩]
def state48 : List Endpoint := [⟨128, true, (54903/100000)⟩, ⟨234, true, (76997/250000)⟩, ⟨89, true, (28773/40000)⟩, ⟨689, false, (323837/1000000)⟩, ⟨78, true, (383717/1000000)⟩, ⟨59, true, (9591/31250)⟩, ⟨49, true, (394319/1000000)⟩, ⟨48, true, (50573/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 58, [11, 90, 75], ⟨129, true, (8451/25000)⟩⟩, ⟨.polynomial 61, [11, 41, 76], ⟨139, true, (396013/1000000)⟩⟩, ⟨.polynomial 67, [80, 77, 25], ⟨169, true, (319319/1000000)⟩⟩, ⟨.polynomial 68, [102, 5, 42, 45, 75], ⟨28, true, (166837/1000000)⟩⟩, ⟨.polynomial 69, [87, 56, 86, 34, 63], ⟨489, true, (43753/250000)⟩⟩, ⟨.polynomial 84, [13, 81, 41, 86, 67], ⟨17, true, (48167/500000)⟩⟩, ⟨.polynomial 11, [95, 85, 4, 90, 70], ⟨149, true, (69767/500000)⟩⟩, ⟨.polynomial 85, [36, 22, 20, 99, 24], ⟨46, true, (191111/1000000)⟩⟩]
def state49 : List Endpoint := [⟨46, true, (191111/1000000)⟩, ⟨149, true, (69767/500000)⟩, ⟨17, true, (48167/500000)⟩, ⟨489, true, (43753/250000)⟩, ⟨28, true, (166837/1000000)⟩, ⟨169, true, (319319/1000000)⟩, ⟨139, true, (396013/1000000)⟩, ⟨129, true, (8451/25000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 86, [37, 82, 104, 52, 27], ⟨268, true, (52779/500000)⟩⟩, ⟨.polynomial 97, [105, 6, 22, 86, 12], ⟨16, true, (4357/20000)⟩⟩, ⟨.polynomial 71, [30, 7, 22, 95, 27], ⟨136, true, (29/160)⟩⟩, ⟨.polynomial 73, [18, 85, 107, 58, 37], ⟨468, true, (30861/250000)⟩⟩, ⟨.polynomial 18, [18, 102, 107, 103, 85], ⟨479, true, (153171/1000000)⟩⟩, ⟨.polynomial 87, [108, 46, 15, 103, 86], ⟨789, true, (243129/1000000)⟩⟩, ⟨.polynomial 25, [45, 104, 92, 105, 95, 55, 81], ⟨467, true, (94177/500000)⟩⟩, ⟨.polynomial 26, [96, 48, 91, 106, 45, 105, 82], ⟨478, true, (252317/1000000)⟩⟩]
def state50 : List Endpoint := [⟨478, true, (252317/1000000)⟩, ⟨467, true, (94177/500000)⟩, ⟨789, true, (243129/1000000)⟩, ⟨479, true, (153171/1000000)⟩, ⟨468, true, (30861/250000)⟩, ⟨136, true, (29/160)⟩, ⟨16, true, (4357/20000)⟩, ⟨268, true, (52779/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨478, true, (252317/1000000)⟩, ⟨467, true, (94177/500000)⟩, ⟨789, true, (243129/1000000)⟩, ⟨479, true, (153171/1000000)⟩, ⟨468, true, (30861/250000)⟩, ⟨136, true, (29/160)⟩, ⟨16, true, (4357/20000)⟩, ⟨268, true, (52779/500000)⟩, ⟨46, true, (191111/1000000)⟩, ⟨149, true, (69767/500000)⟩, ⟨17, true, (48167/500000)⟩, ⟨489, true, (43753/250000)⟩, ⟨28, true, (166837/1000000)⟩, ⟨169, true, (319319/1000000)⟩, ⟨129, true, (8451/25000)⟩, ⟨128, true, (54903/100000)⟩, ⟨234, true, (76997/250000)⟩, ⟨89, true, (28773/40000)⟩, ⟨78, true, (383717/1000000)⟩, ⟨59, true, (9591/31250)⟩, ⟨137, true, (17407/125000)⟩, ⟨126, true, (21983/62500)⟩, ⟨69, true, (439261/1000000)⟩, ⟨67, true, (197717/1000000)⟩, ⟨469, true, (206769/1000000)⟩, ⟨269, false, (197693/500000)⟩, ⟨69, false, (57007/100000)⟩, ⟨236, true, (30497/250000)⟩, ⟨367, true, (57399/500000)⟩, ⟨78, false, (49353/100000)⟩, ⟨13, true, (281939/1000000)⟩, ⟨123, true, (307863/1000000)⟩, ⟨18, true, (400801/1000000)⟩, ⟨29, true, (379999/1000000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨14, false, (356347/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 26, 28, 29, 30, 31, 33, 34, 36, 41, 42, 43, 44, 52, 55, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 27, [75, 20, 34, 30, 74, 66, 41], ⟨47, true, (74241/500000)⟩⟩, ⟨.polynomial 76, [13, 63, 18, 28, 34, 64, 44], ⟨36, true, (35651/200000)⟩⟩, ⟨.polynomial 28, [69, 34, 74, 17, 35, 55, 40], ⟨27, true, (97569/500000)⟩⟩, ⟨.polynomial 98, [19, 58, 73, 31, 34, 4, 45], ⟨267, true, (18187/100000)⟩⟩, ⟨.polynomial 30, [71, 77, 76, 11, 37, 55, 41], ⟨689, true, (45551/250000)⟩⟩, ⟨.polynomial 78, [81, 0, 76, 27, 17, 67, 30], ⟨38, true, (185419/1000000)⟩⟩, ⟨.polynomial 31, [22, 19, 76, 68, 37, 30, 48], ⟨269, true, (254531/1000000)⟩⟩, ⟨.polynomial 79, [23, 59, 73, 74, 38, 10, 53], ⟨379, true, (32767/200000)⟩⟩]
def state51 : List Endpoint := [⟨379, true, (32767/200000)⟩, ⟨269, true, (254531/1000000)⟩, ⟨38, true, (185419/1000000)⟩, ⟨689, true, (45551/250000)⟩, ⟨267, true, (18187/100000)⟩, ⟨27, true, (97569/500000)⟩, ⟨36, true, (35651/200000)⟩, ⟨47, true, (74241/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 34, [5, 58, 75], ⟨79, false, (193167/1000000)⟩⟩, ⟨.polynomial 34, [6, 81, 76], ⟨29, true, (190569/500000)⟩⟩, ⟨.polynomial 80, [9, 20, 68], ⟨14, true, (42227/125000)⟩⟩, ⟨.polynomial 35, [19, 84, 15], ⟨48, true, (81511/200000)⟩⟩, ⟨.polynomial 36, [11, 84, 15], ⟨49, true, (394653/1000000)⟩⟩, ⟨.polynomial 89, [87, 23, 70], ⟨15, true, (141167/500000)⟩⟩, ⟨.polynomial 37, [20, 87, 68], ⟨18, true, (8077/20000)⟩⟩, ⟨.polynomial 81, [50, 44, 68], ⟨18, false, (137661/200000)⟩⟩]
def state52 : List Endpoint := [⟨18, false, (137661/200000)⟩, ⟨18, true, (8077/20000)⟩, ⟨15, true, (141167/500000)⟩, ⟨49, true, (394653/1000000)⟩, ⟨48, true, (81511/200000)⟩, ⟨14, true, (42227/125000)⟩, ⟨29, true, (190569/500000)⟩, ⟨79, false, (193167/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 90, [34, 88, 18], ⟨89, true, (359923/500000)⟩⟩, ⟨.polynomial 91, [38, 24, 71], ⟨128, true, (275143/500000)⟩⟩, ⟨.polynomial 42, [25, 11, 13], ⟨289, true, (542293/1000000)⟩⟩, ⟨.polynomial 92, [61, 84, 24], ⟨146, false, (291173/500000)⟩⟩, ⟨.polynomial 45, [78, 21, 75], ⟨146, true, (187177/500000)⟩⟩, ⟨.polynomial 46, [79, 21, 74], ⟨148, true, (438317/1000000)⟩⟩, ⟨.polynomial 47, [12, 48], ⟨26, true, (168747/1000000)⟩⟩, ⟨.polynomial 49, [39], ⟨123, true, (76997/250000)⟩⟩]
def state53 : List Endpoint := [⟨123, true, (76997/250000)⟩, ⟨26, true, (168747/1000000)⟩, ⟨148, true, (438317/1000000)⟩, ⟨146, true, (187177/500000)⟩, ⟨146, false, (291173/500000)⟩, ⟨289, true, (542293/1000000)⟩, ⟨128, true, (275143/500000)⟩, ⟨89, true, (359923/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 50, [10], ⟨13, true, (141167/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [75, 92, 97, 22, 37, 72], ⟨78, false, (246511/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [76, 93, 98, 23, 24, 53, 88], ⟨367, true, (57537/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [77, 94, 99, 24, 14, 95], ⟨479, true, (38309/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [78, 95, 100, 25, 50, 21], ⟨679, true, (134057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [79, 96, 101, 26, 12, 10], ⟨789, true, (60969/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [78, 88, 40, 29, 49, 89, 86], ⟨579, true, (120913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [15, 85, 104, 37, 107, 7, 102], ⟨236, true, (1907/15625)⟩⟩]
def state54 : List Endpoint := [⟨236, true, (1907/15625)⟩, ⟨579, true, (120913/1000000)⟩, ⟨789, true, (60969/250000)⟩, ⟨679, true, (134057/1000000)⟩, ⟨479, true, (38309/250000)⟩, ⟨367, true, (57537/500000)⟩, ⟨78, false, (246511/500000)⟩, ⟨13, true, (141167/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,7, false⟩, [6, 83, 105, 55, 6], ⟨67, false, (153511/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [7, 84, 106, 56, 24, 80], ⟨69, false, (14239/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [8, 85, 107, 57, 24, 101, 77], ⟨269, false, (394777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [9, 86, 108, 58, 23, 35], ⟨468, true, (124473/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [10, 87, 109, 59, 23, 8, 47], ⟨469, true, (207507/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [82, 1, 44, 106, 34, 36, 55], ⟨67, true, (198509/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [83, 2, 45, 107, 28, 25, 21], ⟨69, true, (440639/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [79, 34, 101, 102, 15, 21, 53], ⟨126, true, (352329/1000000)⟩⟩]
def state55 : List Endpoint := [⟨126, true, (352329/1000000)⟩, ⟨69, true, (440639/1000000)⟩, ⟨67, true, (198509/1000000)⟩, ⟨469, true, (207507/1000000)⟩, ⟨468, true, (124473/1000000)⟩, ⟨269, false, (394777/1000000)⟩, ⟨69, false, (14239/25000)⟩, ⟨67, false, (153511/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨126, true, (352329/1000000)⟩, ⟨69, true, (440639/1000000)⟩, ⟨67, true, (198509/1000000)⟩, ⟨469, true, (207507/1000000)⟩, ⟨468, true, (124473/1000000)⟩, ⟨269, false, (394777/1000000)⟩, ⟨69, false, (14239/25000)⟩, ⟨67, false, (153511/500000)⟩, ⟨236, true, (1907/15625)⟩, ⟨579, true, (120913/1000000)⟩, ⟨789, true, (60969/250000)⟩, ⟨679, true, (134057/1000000)⟩, ⟨479, true, (38309/250000)⟩, ⟨367, true, (57537/500000)⟩, ⟨78, false, (246511/500000)⟩, ⟨13, true, (141167/500000)⟩, ⟨123, true, (76997/250000)⟩, ⟨26, true, (168747/1000000)⟩, ⟨148, true, (438317/1000000)⟩, ⟨146, true, (187177/500000)⟩, ⟨146, false, (291173/500000)⟩, ⟨289, true, (542293/1000000)⟩, ⟨18, true, (8077/20000)⟩, ⟨14, true, (42227/125000)⟩, ⟨29, true, (190569/500000)⟩, ⟨379, true, (32767/200000)⟩, ⟨269, true, (254531/1000000)⟩, ⟨38, true, (185419/1000000)⟩, ⟨267, true, (18187/100000)⟩, ⟨47, true, (74241/500000)⟩, ⟨478, true, (252317/1000000)⟩, ⟨467, true, (94177/500000)⟩, ⟨136, true, (29/160)⟩, ⟨268, true, (52779/500000)⟩, ⟨46, true, (191111/1000000)⟩, ⟨149, true, (69767/500000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 29, 30, 32, 33, 34, 36, 39, 40, 41, 45, 47, 48, 49, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [20, 56, 31, 59, 71, 0], ⟨127, true, (38119/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [21, 57, 32, 60, 68, 33], ⟨137, true, (2184/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [43, 56, 32, 61, 25, 24], ⟨17, true, (4839/50000)⟩⟩, ⟨.polynomial 83, [32, 0, 62], ⟨14, true, (169131/500000)⟩⟩, ⟨.polynomial 52, [38, 78, 8], ⟨48, true, (51073/125000)⟩⟩, ⟨.polynomial 53, [34, 78, 17], ⟨49, true, (197359/500000)⟩⟩, ⟨.polynomial 54, [81, 79, 15], ⟨59, true, (306913/1000000)⟩⟩, ⟨.polynomial 56, [9, 81, 59], ⟨78, true, (384509/1000000)⟩⟩]
def state56 : List Endpoint := [⟨78, true, (384509/1000000)⟩, ⟨59, true, (306913/1000000)⟩, ⟨49, true, (197359/500000)⟩, ⟨48, true, (51073/125000)⟩, ⟨14, true, (169131/500000)⟩, ⟨17, true, (4839/50000)⟩, ⟨137, true, (2184/15625)⟩, ⟨127, true, (38119/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 96, [57, 82, 9], ⟨689, false, (322459/1000000)⟩⟩, ⟨.polynomial 94, [1, 82, 19], ⟨89, true, (144277/200000)⟩⟩, ⟨.polynomial 57, [18, 80, 76], ⟨234, true, (19253/62500)⟩⟩, ⟨.polynomial 1, [11, 44, 66], ⟨128, true, (550887/1000000)⟩⟩, ⟨.polynomial 58, [11, 80, 65], ⟨129, true, (84619/250000)⟩⟩, ⟨.polynomial 61, [11, 38, 66], ⟨139, true, (396611/1000000)⟩⟩, ⟨.polynomial 67, [70, 67, 25], ⟨169, true, (320057/1000000)⟩⟩, ⟨.polynomial 68, [92, 5, 39, 42, 65], ⟨28, true, (21037/125000)⟩⟩]
def state57 : List Endpoint := [⟨28, true, (21037/125000)⟩, ⟨169, true, (320057/1000000)⟩, ⟨139, true, (396611/1000000)⟩, ⟨129, true, (84619/250000)⟩, ⟨128, true, (550887/1000000)⟩, ⟨234, true, (19253/62500)⟩, ⟨89, true, (144277/200000)⟩, ⟨689, false, (322459/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 69, [77, 51, 76, 34, 54], ⟨489, true, (175621/1000000)⟩⟩, ⟨.polynomial 84, [13, 71, 39, 76, 58], ⟨17, true, (48419/500000)⟩⟩, ⟨.polynomial 11, [85, 75, 4, 80, 61], ⟨149, true, (139633/1000000)⟩⟩, ⟨.polynomial 85, [36, 22, 20, 89, 24], ⟨46, true, (96251/500000)⟩⟩, ⟨.polynomial 86, [37, 72, 94, 48, 27], ⟨268, true, (21241/200000)⟩⟩, ⟨.polynomial 97, [95, 6, 22, 76, 12], ⟨16, true, (219391/1000000)⟩⟩, ⟨.polynomial 71, [30, 7, 22, 85, 27], ⟨136, true, (45487/250000)⟩⟩, ⟨.polynomial 73, [18, 75, 97, 53, 37], ⟨468, true, (124667/1000000)⟩⟩]
def state58 : List Endpoint := [⟨468, true, (124667/1000000)⟩, ⟨136, true, (45487/250000)⟩, ⟨16, true, (219391/1000000)⟩, ⟨268, true, (21241/200000)⟩, ⟨46, true, (96251/500000)⟩, ⟨149, true, (139633/1000000)⟩, ⟨17, true, (48419/500000)⟩, ⟨489, true, (175621/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 18, [18, 92, 97, 93, 75], ⟨479, true, (153249/1000000)⟩⟩, ⟨.polynomial 87, [98, 46, 15, 93, 76], ⟨789, true, (122087/500000)⟩⟩, ⟨.polynomial 25, [45, 94, 82, 95, 85, 52, 72], ⟨467, true, (188667/1000000)⟩⟩, ⟨.polynomial 26, [86, 48, 81, 96, 45, 95, 73], ⟨478, true, (15829/62500)⟩⟩, ⟨.polynomial 27, [104, 26, 64, 43, 103, 95, 71], ⟨47, true, (7433/50000)⟩⟩, ⟨.polynomial 76, [13, 92, 19, 37, 53, 93, 74], ⟨36, true, (35789/200000)⟩⟩, ⟨.polynomial 28, [98, 52, 103, 18, 54, 84, 70], ⟨27, true, (7841/40000)⟩⟩, ⟨.polynomial 98, [20, 87, 102, 44, 47, 4, 75], ⟨267, true, (182211/1000000)⟩⟩]
def state59 : List Endpoint := [⟨267, true, (182211/1000000)⟩, ⟨27, true, (7841/40000)⟩, ⟨36, true, (35789/200000)⟩, ⟨47, true, (7433/50000)⟩, ⟨478, true, (15829/62500)⟩, ⟨467, true, (188667/1000000)⟩, ⟨789, true, (122087/500000)⟩, ⟨479, true, (153249/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨267, true, (182211/1000000)⟩, ⟨27, true, (7841/40000)⟩, ⟨36, true, (35789/200000)⟩, ⟨47, true, (7433/50000)⟩, ⟨478, true, (15829/62500)⟩, ⟨467, true, (188667/1000000)⟩, ⟨789, true, (122087/500000)⟩, ⟨479, true, (153249/1000000)⟩, ⟨468, true, (124667/1000000)⟩, ⟨136, true, (45487/250000)⟩, ⟨16, true, (219391/1000000)⟩, ⟨268, true, (21241/200000)⟩, ⟨46, true, (96251/500000)⟩, ⟨149, true, (139633/1000000)⟩, ⟨17, true, (48419/500000)⟩, ⟨489, true, (175621/1000000)⟩, ⟨28, true, (21037/125000)⟩, ⟨169, true, (320057/1000000)⟩, ⟨129, true, (84619/250000)⟩, ⟨234, true, (19253/62500)⟩, ⟨78, true, (384509/1000000)⟩, ⟨59, true, (306913/1000000)⟩, ⟨126, true, (352329/1000000)⟩, ⟨69, true, (440639/1000000)⟩, ⟨67, true, (198509/1000000)⟩, ⟨469, true, (207507/1000000)⟩, ⟨269, false, (394777/1000000)⟩, ⟨69, false, (14239/25000)⟩, ⟨236, true, (1907/15625)⟩, ⟨78, false, (246511/500000)⟩, ⟨123, true, (76997/250000)⟩, ⟨29, true, (190569/500000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨124, false, (214149/250000)⟩, ⟨89, false, (428049/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 24, 25, 32, 33, 34, 35, 37, 38, 40, 46, 48, 56, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 30, [64, 70, 69, 11, 31, 48, 35], ⟨689, true, (91383/500000)⟩⟩, ⟨.polynomial 78, [74, 0, 69, 24, 17, 60, 27], ⟨38, true, (37301/200000)⟩⟩, ⟨.polynomial 31, [21, 19, 69, 61, 32, 27, 42], ⟨269, true, (127557/500000)⟩⟩, ⟨.polynomial 79, [22, 52, 66, 67, 33, 10, 47], ⟨379, true, (40973/250000)⟩⟩, ⟨.polynomial 34, [5, 51, 68], ⟨79, false, (4807/25000)⟩⟩, ⟨.polynomial 34, [6, 74, 69], ⟨29, true, (15281/40000)⟩⟩, ⟨.polynomial 80, [9, 20, 61], ⟨14, true, (169249/500000)⟩⟩, ⟨.polynomial 35, [19, 77, 15], ⟨48, true, (410169/1000000)⟩⟩]
def state60 : List Endpoint := [⟨48, true, (410169/1000000)⟩, ⟨14, true, (169249/500000)⟩, ⟨29, true, (15281/40000)⟩, ⟨79, false, (4807/25000)⟩, ⟨379, true, (40973/250000)⟩, ⟨269, true, (127557/500000)⟩, ⟨38, true, (37301/200000)⟩, ⟨689, true, (91383/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 36, [11, 77, 15], ⟨49, true, (394909/1000000)⟩⟩, ⟨.polynomial 89, [80, 23, 63], ⟨15, true, (141419/500000)⟩⟩, ⟨.polynomial 37, [20, 80, 61], ⟨18, true, (405391/1000000)⟩⟩, ⟨.polynomial 81, [44, 40, 61], ⟨18, false, (687797/1000000)⟩⟩, ⟨.polynomial 90, [32, 81, 18], ⟨89, true, (721683/1000000)⟩⟩, ⟨.polynomial 91, [35, 24, 64], ⟨128, true, (275767/500000)⟩⟩, ⟨.polynomial 42, [25, 11, 13], ⟨289, true, (108817/200000)⟩⟩, ⟨.polynomial 92, [55, 77, 24], ⟨146, false, (36353/62500)⟩⟩]
def state61 : List Endpoint := [⟨146, false, (36353/62500)⟩, ⟨289, true, (108817/200000)⟩, ⟨128, true, (275767/500000)⟩, ⟨89, true, (721683/1000000)⟩, ⟨18, false, (687797/1000000)⟩, ⟨18, true, (405391/1000000)⟩, ⟨15, true, (141419/500000)⟩, ⟨49, true, (394909/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 45, [71, 21, 68], ⟨146, true, (374667/1000000)⟩⟩, ⟨.polynomial 46, [72, 21, 67], ⟨148, true, (13727/31250)⟩⟩, ⟨.polynomial 47, [12, 45], ⟨26, true, (16933/100000)⟩⟩, ⟨.polynomial 49, [38], ⟨123, true, (19253/62500)⟩⟩, ⟨.polynomial 50, [10], ⟨13, true, (141419/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [68, 85, 90, 22, 37, 66], ⟨78, false, (24637/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [69, 86, 91, 23, 24, 50, 81], ⟨367, true, (115219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [70, 87, 92, 24, 14, 88], ⟨479, true, (30657/200000)⟩⟩]
def state62 : List Endpoint := [⟨479, true, (30657/200000)⟩, ⟨367, true, (115219/1000000)⟩, ⟨78, false, (24637/50000)⟩, ⟨13, true, (141419/500000)⟩, ⟨123, true, (19253/62500)⟩, ⟨26, true, (16933/100000)⟩, ⟨148, true, (13727/31250)⟩, ⟨146, true, (374667/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [71, 88, 93, 25, 47, 21], ⟨679, true, (33609/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [72, 89, 94, 26, 12, 10], ⟨789, true, (122289/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [14, 77, 96, 36, 99, 6, 94], ⟨236, true, (122077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,7, false⟩, [5, 75, 97, 51, 5], ⟨67, false, (15337/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [6, 76, 98, 52, 23, 73], ⟨69, false, (569229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [7, 77, 99, 53, 23, 93, 70], ⟨269, false, (394391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [8, 78, 100, 54, 22, 34], ⟨468, true, (3913/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [9, 79, 101, 55, 22, 7, 46], ⟨469, true, (207887/1000000)⟩⟩]
def state63 : List Endpoint := [⟨469, true, (207887/1000000)⟩, ⟨468, true, (3913/31250)⟩, ⟨269, false, (394391/1000000)⟩, ⟨69, false, (569229/1000000)⟩, ⟨67, false, (15337/50000)⟩, ⟨236, true, (122077/1000000)⟩, ⟨789, true, (122289/500000)⟩, ⟨679, true, (33609/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [75, 1, 43, 98, 33, 35, 52], ⟨67, true, (99507/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [76, 2, 44, 99, 27, 24, 20], ⟨69, true, (22079/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [72, 33, 93, 94, 14, 20, 52], ⟨126, true, (88161/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [19, 87, 40, 90, 102, 0], ⟨127, true, (152709/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [20, 88, 41, 91, 99, 45], ⟨137, true, (28011/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [74, 87, 41, 92, 30, 26], ⟨17, true, (9707/100000)⟩⟩, ⟨.polynomial 83, [41, 0, 93], ⟨14, true, (33873/100000)⟩⟩, ⟨.polynomial 52, [51, 109, 8], ⟨48, true, (205359/500000)⟩⟩]
def state64 : List Endpoint := [⟨48, true, (205359/500000)⟩, ⟨14, true, (33873/100000)⟩, ⟨17, true, (9707/100000)⟩, ⟨137, true, (28011/200000)⟩, ⟨127, true, (152709/1000000)⟩, ⟨126, true, (88161/250000)⟩, ⟨69, true, (22079/50000)⟩, ⟨67, true, (99507/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨48, true, (205359/500000)⟩, ⟨14, true, (33873/100000)⟩, ⟨137, true, (28011/200000)⟩, ⟨127, true, (152709/1000000)⟩, ⟨126, true, (88161/250000)⟩, ⟨69, true, (22079/50000)⟩, ⟨67, true, (99507/500000)⟩, ⟨469, true, (207887/1000000)⟩, ⟨269, false, (394391/1000000)⟩, ⟨69, false, (569229/1000000)⟩, ⟨67, false, (15337/50000)⟩, ⟨236, true, (122077/1000000)⟩, ⟨789, true, (122289/500000)⟩, ⟨679, true, (33609/250000)⟩, ⟨479, true, (30657/200000)⟩, ⟨367, true, (115219/1000000)⟩, ⟨78, false, (24637/50000)⟩, ⟨13, true, (141419/500000)⟩, ⟨123, true, (19253/62500)⟩, ⟨26, true, (16933/100000)⟩, ⟨148, true, (13727/31250)⟩, ⟨146, true, (374667/1000000)⟩, ⟨289, true, (108817/200000)⟩, ⟨18, true, (405391/1000000)⟩, ⟨29, true, (15281/40000)⟩, ⟨379, true, (40973/250000)⟩, ⟨269, true, (127557/500000)⟩, ⟨38, true, (37301/200000)⟩, ⟨267, true, (182211/1000000)⟩, ⟨47, true, (7433/50000)⟩, ⟨478, true, (15829/62500)⟩, ⟨268, true, (21241/200000)⟩, ⟨149, true, (139633/1000000)⟩, ⟨59, true, (306913/1000000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨148, false, (356347/500000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨89, false, (428049/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35851/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 34, 36, 37, 38, 40, 43, 44, 51, 53, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 53, [29, 70, 14], ⟨49, true, (78989/200000)⟩⟩, ⟨.polynomial 56, [7, 72, 50], ⟨78, true, (192507/500000)⟩⟩, ⟨.polynomial 96, [48, 73, 7], ⟨689, false, (160759/500000)⟩⟩, ⟨.polynomial 94, [1, 73, 15], ⟨89, true, (22581/31250)⟩⟩, ⟨.polynomial 57, [15, 71, 67], ⟨234, true, (308077/1000000)⟩⟩, ⟨.polynomial 1, [9, 36, 57], ⟨128, true, (551849/1000000)⟩⟩, ⟨.polynomial 58, [9, 71, 56], ⟨129, true, (338709/1000000)⟩⟩, ⟨.polynomial 61, [9, 32, 57], ⟨139, true, (396947/1000000)⟩⟩]
def state65 : List Endpoint := [⟨139, true, (396947/1000000)⟩, ⟨129, true, (338709/1000000)⟩, ⟨128, true, (551849/1000000)⟩, ⟨234, true, (308077/1000000)⟩, ⟨89, true, (22581/31250)⟩, ⟨689, false, (160759/500000)⟩, ⟨78, true, (192507/500000)⟩, ⟨49, true, (78989/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 67, [61, 58, 21], ⟨169, true, (80109/250000)⟩⟩, ⟨.polynomial 68, [83, 5, 33, 36, 56], ⟨28, true, (169141/1000000)⟩⟩, ⟨.polynomial 69, [68, 42, 67, 30, 46], ⟨489, true, (175939/1000000)⟩⟩, ⟨.polynomial 84, [12, 62, 34, 67, 50], ⟨17, true, (971/10000)⟩⟩, ⟨.polynomial 11, [76, 66, 4, 71, 53], ⟨149, true, (17461/125000)⟩⟩, ⟨.polynomial 85, [32, 20, 18, 80, 21], ⟨46, true, (96691/500000)⟩⟩, ⟨.polynomial 86, [33, 63, 85, 42, 24], ⟨268, true, (106583/1000000)⟩⟩, ⟨.polynomial 97, [86, 6, 20, 67, 12], ⟨16, true, (44083/200000)⟩⟩]
def state66 : List Endpoint := [⟨16, true, (44083/200000)⟩, ⟨268, true, (106583/1000000)⟩, ⟨46, true, (96691/500000)⟩, ⟨149, true, (17461/125000)⟩, ⟨17, true, (971/10000)⟩, ⟨489, true, (175939/1000000)⟩, ⟨28, true, (169141/1000000)⟩, ⟨169, true, (80109/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 71, [27, 7, 20, 76, 24], ⟨136, true, (182341/1000000)⟩⟩, ⟨.polynomial 73, [17, 66, 88, 47, 33], ⟨468, true, (3133/25000)⟩⟩, ⟨.polynomial 18, [17, 83, 88, 84, 66], ⟨479, true, (38323/250000)⟩⟩, ⟨.polynomial 87, [89, 41, 15, 84, 67], ⟨789, true, (244753/1000000)⟩⟩, ⟨.polynomial 25, [41, 85, 73, 86, 76, 46, 64], ⟨467, true, (188831/1000000)⟩⟩, ⟨.polynomial 26, [77, 43, 72, 87, 41, 86, 65], ⟨478, true, (253767/1000000)⟩⟩, ⟨.polynomial 27, [95, 24, 56, 39, 94, 86, 63], ⟨47, true, (148799/1000000)⟩⟩, ⟨.polynomial 76, [13, 83, 19, 34, 47, 84, 66], ⟨36, true, (22421/125000)⟩⟩]
def state67 : List Endpoint := [⟨36, true, (22421/125000)⟩, ⟨47, true, (148799/1000000)⟩, ⟨478, true, (253767/1000000)⟩, ⟨467, true, (188831/1000000)⟩, ⟨789, true, (244753/1000000)⟩, ⟨479, true, (38323/250000)⟩, ⟨468, true, (3133/25000)⟩, ⟨136, true, (182341/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 28, [89, 47, 94, 18, 48, 75, 62], ⟨27, true, (98261/500000)⟩⟩, ⟨.polynomial 98, [20, 78, 93, 40, 43, 4, 67], ⟨267, true, (45597/250000)⟩⟩, ⟨.polynomial 30, [91, 97, 96, 11, 50, 75, 63], ⟨689, true, (36633/200000)⟩⟩, ⟨.polynomial 78, [101, 0, 96, 32, 17, 87, 35], ⟨38, true, (187203/1000000)⟩⟩, ⟨.polynomial 31, [23, 19, 96, 88, 46, 35, 70], ⟨269, true, (63853/250000)⟩⟩, ⟨.polynomial 34, [4, 77, 94], ⟨79, false, (191783/1000000)⟩⟩, ⟨.polynomial 34, [5, 100, 95], ⟨29, true, (191261/500000)⟩⟩, ⟨.polynomial 35, [17, 102, 13], ⟨48, true, (205851/500000)⟩⟩]
def state68 : List Endpoint := [⟨48, true, (205851/500000)⟩, ⟨29, true, (191261/500000)⟩, ⟨79, false, (191783/1000000)⟩, ⟨269, true, (63853/250000)⟩, ⟨38, true, (187203/1000000)⟩, ⟨689, true, (36633/200000)⟩, ⟨267, true, (45597/250000)⟩, ⟨27, true, (98261/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨48, true, (205851/500000)⟩, ⟨29, true, (191261/500000)⟩, ⟨79, false, (191783/1000000)⟩, ⟨269, true, (63853/250000)⟩, ⟨38, true, (187203/1000000)⟩, ⟨689, true, (36633/200000)⟩, ⟨267, true, (45597/250000)⟩, ⟨27, true, (98261/500000)⟩, ⟨36, true, (22421/125000)⟩, ⟨47, true, (148799/1000000)⟩, ⟨478, true, (253767/1000000)⟩, ⟨467, true, (188831/1000000)⟩, ⟨789, true, (244753/1000000)⟩, ⟨479, true, (38323/250000)⟩, ⟨136, true, (182341/1000000)⟩, ⟨16, true, (44083/200000)⟩, ⟨268, true, (106583/1000000)⟩, ⟨46, true, (96691/500000)⟩, ⟨149, true, (17461/125000)⟩, ⟨17, true, (971/10000)⟩, ⟨489, true, (175939/1000000)⟩, ⟨28, true, (169141/1000000)⟩, ⟨129, true, (338709/1000000)⟩, ⟨234, true, (308077/1000000)⟩, ⟨78, true, (192507/500000)⟩, ⟨126, true, (88161/250000)⟩, ⟨69, true, (22079/50000)⟩, ⟨67, true, (99507/500000)⟩, ⟨69, false, (569229/1000000)⟩, ⟨236, true, (122077/1000000)⟩, ⟨78, false, (24637/50000)⟩, ⟨59, true, (306913/1000000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨89, false, (428049/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 30, 36, 37, 38, 41, 43, 48, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 36, [9, 66, 13], ⟨49, true, (395091/1000000)⟩⟩, ⟨.polynomial 89, [69, 20, 53], ⟨15, true, (2831/10000)⟩⟩, ⟨.polynomial 37, [17, 69, 51], ⟨18, true, (81283/200000)⟩⟩, ⟨.polynomial 81, [36, 33, 51], ⟨18, false, (137503/200000)⟩⟩, ⟨.polynomial 90, [28, 70, 16], ⟨89, true, (722767/1000000)⟩⟩, ⟨.polynomial 91, [30, 21, 54], ⟨128, true, (552227/1000000)⟩⟩, ⟨.polynomial 42, [22, 9, 11], ⟨289, true, (13629/25000)⟩⟩, ⟨.polynomial 92, [46, 66, 21], ⟨146, false, (116251/200000)⟩⟩]
def state69 : List Endpoint := [⟨146, false, (116251/200000)⟩, ⟨289, true, (13629/25000)⟩, ⟨128, true, (552227/1000000)⟩, ⟨89, true, (722767/1000000)⟩, ⟨18, false, (137503/200000)⟩, ⟨18, true, (81283/200000)⟩, ⟨15, true, (2831/10000)⟩, ⟨49, true, (395091/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 45, [61, 19, 58], ⟨146, true, (374831/1000000)⟩⟩, ⟨.polynomial 46, [62, 19, 57], ⟨148, true, (439767/1000000)⟩⟩, ⟨.polynomial 47, [11, 38], ⟨26, true, (84837/500000)⟩⟩, ⟨.polynomial 49, [34], ⟨123, true, (308077/1000000)⟩⟩, ⟨.polynomial 50, [10], ⟨13, true, (2831/10000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [58, 74, 79, 20, 34, 56], ⟨78, false, (492577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [59, 75, 80, 21, 22, 43, 70], ⟨367, true, (57653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [60, 76, 81, 22, 14, 77], ⟨479, true, (153321/1000000)⟩⟩]
def state70 : List Endpoint := [⟨479, true, (153321/1000000)⟩, ⟨367, true, (57653/500000)⟩, ⟨78, false, (492577/1000000)⟩, ⟨13, true, (2831/10000)⟩, ⟨123, true, (308077/1000000)⟩, ⟨26, true, (84837/500000)⟩, ⟨148, true, (439767/1000000)⟩, ⟨146, true, (374831/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [61, 77, 82, 23, 42, 19], ⟨679, true, (33669/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [62, 78, 83, 24, 12, 10], ⟨789, true, (48999/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [14, 67, 85, 33, 88, 6, 83], ⟨236, true, (122093/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,7, false⟩, [5, 65, 86, 46, 5], ⟨67, false, (306577/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [6, 66, 87, 47, 22, 63], ⟨69, false, (7113/12500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [7, 67, 88, 48, 22, 82, 61], ⟨269, false, (39417/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [8, 68, 89, 49, 22, 32], ⟨468, true, (62821/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [9, 69, 90, 50, 22, 7, 43], ⟨469, true, (104053/500000)⟩⟩]
def state71 : List Endpoint := [⟨469, true, (104053/500000)⟩, ⟨468, true, (62821/500000)⟩, ⟨269, false, (39417/100000)⟩, ⟨69, false, (7113/12500)⟩, ⟨67, false, (306577/1000000)⟩, ⟨236, true, (122093/1000000)⟩, ⟨789, true, (48999/200000)⟩, ⟨679, true, (33669/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [66, 1, 40, 87, 31, 33, 48], ⟨67, true, (49833/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [67, 2, 41, 88, 26, 24, 20], ⟨69, true, (110531/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [63, 31, 82, 83, 14, 20, 48], ⟨126, true, (176407/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [19, 77, 38, 80, 91, 0], ⟨127, true, (3821/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [20, 78, 39, 81, 88, 42], ⟨137, true, (140213/1000000)⟩⟩, ⟨.polynomial 52, [46, 96, 6], ⟨48, true, (51503/125000)⟩⟩, ⟨.polynomial 53, [39, 96, 14], ⟨49, true, (4939/12500)⟩⟩, ⟨.polynomial 56, [6, 98, 77], ⟨78, true, (96333/250000)⟩⟩]
def state72 : List Endpoint := [⟨78, true, (96333/250000)⟩, ⟨49, true, (4939/12500)⟩, ⟨48, true, (51503/125000)⟩, ⟨137, true, (140213/1000000)⟩, ⟨127, true, (3821/25000)⟩, ⟨126, true, (176407/500000)⟩, ⟨69, true, (110531/250000)⟩, ⟨67, true, (49833/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨78, true, (96333/250000)⟩, ⟨49, true, (4939/12500)⟩, ⟨48, true, (51503/125000)⟩, ⟨137, true, (140213/1000000)⟩, ⟨127, true, (3821/25000)⟩, ⟨126, true, (176407/500000)⟩, ⟨69, true, (110531/250000)⟩, ⟨67, true, (49833/250000)⟩, ⟨469, true, (104053/500000)⟩, ⟨269, false, (39417/100000)⟩, ⟨69, false, (7113/12500)⟩, ⟨67, false, (306577/1000000)⟩, ⟨236, true, (122093/1000000)⟩, ⟨789, true, (48999/200000)⟩, ⟨679, true, (33669/250000)⟩, ⟨367, true, (57653/500000)⟩, ⟨78, false, (492577/1000000)⟩, ⟨13, true, (2831/10000)⟩, ⟨123, true, (308077/1000000)⟩, ⟨26, true, (84837/500000)⟩, ⟨148, true, (439767/1000000)⟩, ⟨146, true, (374831/1000000)⟩, ⟨289, true, (13629/25000)⟩, ⟨18, true, (81283/200000)⟩, ⟨29, true, (191261/500000)⟩, ⟨269, true, (63853/250000)⟩, ⟨38, true, (187203/1000000)⟩, ⟨267, true, (45597/250000)⟩, ⟨478, true, (253767/1000000)⟩, ⟨268, true, (106583/1000000)⟩, ⟨149, true, (17461/125000)⟩, ⟨59, true, (306913/1000000)⟩, ⟨457, true, (131813/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨145, false, (153/500)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨135, false, (434773/500000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨89, false, (428049/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (98406520843/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 29, 33, 35, 36, 38, 42, 48, 50, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 96, [43, 66, 6], ⟨689, false, (160487/500000)⟩⟩, ⟨.polynomial 94, [1, 66, 14], ⟨89, true, (723327/1000000)⟩⟩, ⟨.polynomial 57, [14, 64, 60], ⟨234, true, (308093/1000000)⟩⟩, ⟨.polynomial 1, [8, 32, 52], ⟨128, true, (552397/1000000)⟩⟩, ⟨.polynomial 58, [8, 64, 51], ⟨129, true, (8471/25000)⟩⟩, ⟨.polynomial 67, [55, 52, 19], ⟨169, true, (80169/250000)⟩⟩, ⟨.polynomial 68, [75, 4, 30, 32, 50], ⟨28, true, (2651/15625)⟩⟩, ⟨.polynomial 69, [61, 37, 60, 27, 41], ⟨489, true, (44027/250000)⟩⟩]
def state73 : List Endpoint := [⟨489, true, (44027/250000)⟩, ⟨28, true, (2651/15625)⟩, ⟨169, true, (80169/250000)⟩, ⟨129, true, (8471/25000)⟩, ⟨128, true, (552397/1000000)⟩, ⟨234, true, (308093/1000000)⟩, ⟨89, true, (723327/1000000)⟩, ⟨689, false, (160487/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 85, [27, 16, 14, 70, 17], ⟨46, true, (38779/200000)⟩⟩, ⟨.polynomial 86, [28, 55, 75, 36, 20], ⟨268, true, (106797/1000000)⟩⟩, ⟨.polynomial 97, [76, 4, 16, 59, 9], ⟨16, true, (27627/125000)⟩⟩, ⟨.polynomial 71, [23, 5, 16, 66, 20], ⟨136, true, (18257/100000)⟩⟩, ⟨.polynomial 73, [14, 58, 78, 40, 28], ⟨468, true, (125703/1000000)⟩⟩, ⟨.polynomial 18, [14, 73, 78, 74, 58], ⟨479, true, (76663/500000)⟩⟩, ⟨.polynomial 87, [79, 36, 12, 74, 59], ⟨789, true, (245103/1000000)⟩⟩, ⟨.polynomial 25, [36, 75, 65, 76, 67, 40, 56], ⟨467, true, (47229/250000)⟩⟩]
def state74 : List Endpoint := [⟨467, true, (47229/250000)⟩, ⟨789, true, (245103/1000000)⟩, ⟨479, true, (76663/500000)⟩, ⟨468, true, (125703/1000000)⟩, ⟨136, true, (18257/100000)⟩, ⟨16, true, (27627/125000)⟩, ⟨268, true, (106797/1000000)⟩, ⟨46, true, (38779/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 26, [68, 38, 64, 77, 36, 76, 57], ⟨478, true, (254057/1000000)⟩⟩, ⟨.polynomial 27, [85, 20, 49, 34, 84, 76, 55], ⟨47, true, (1191/8000)⟩⟩, ⟨.polynomial 28, [78, 41, 83, 14, 42, 66, 54], ⟨27, true, (98413/500000)⟩⟩, ⟨.polynomial 98, [16, 69, 82, 34, 37, 3, 58], ⟨267, true, (22811/125000)⟩⟩, ⟨.polynomial 30, [80, 86, 85, 10, 44, 66, 55], ⟨689, true, (45847/250000)⟩⟩, ⟨.polynomial 78, [90, 0, 85, 27, 14, 76, 30], ⟨38, true, (46903/250000)⟩⟩, ⟨.polynomial 31, [19, 16, 85, 77, 40, 30, 61], ⟨269, true, (25559/100000)⟩⟩, ⟨.polynomial 34, [4, 88, 83], ⟨29, true, (191413/500000)⟩⟩]
def state75 : List Endpoint := [⟨29, true, (191413/500000)⟩, ⟨269, true, (25559/100000)⟩, ⟨38, true, (46903/250000)⟩, ⟨689, true, (45847/250000)⟩, ⟨267, true, (22811/125000)⟩, ⟨27, true, (98413/500000)⟩, ⟨47, true, (1191/8000)⟩, ⟨478, true, (254057/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨29, true, (191413/500000)⟩, ⟨269, true, (25559/100000)⟩, ⟨38, true, (46903/250000)⟩, ⟨689, true, (45847/250000)⟩, ⟨267, true, (22811/125000)⟩, ⟨27, true, (98413/500000)⟩, ⟨47, true, (1191/8000)⟩, ⟨478, true, (254057/1000000)⟩, ⟨467, true, (47229/250000)⟩, ⟨789, true, (245103/1000000)⟩, ⟨479, true, (76663/500000)⟩, ⟨468, true, (125703/1000000)⟩, ⟨136, true, (18257/100000)⟩, ⟨16, true, (27627/125000)⟩, ⟨268, true, (106797/1000000)⟩, ⟨46, true, (38779/200000)⟩, ⟨489, true, (44027/250000)⟩, ⟨28, true, (2651/15625)⟩, ⟨129, true, (8471/25000)⟩, ⟨234, true, (308093/1000000)⟩, ⟨78, true, (96333/250000)⟩, ⟨126, true, (176407/500000)⟩, ⟨67, true, (49833/250000)⟩, ⟨69, false, (7113/12500)⟩, ⟨78, false, (492577/1000000)⟩, ⟨59, true, (306913/1000000)⟩, ⟨17, false, (11511/40000)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨389, false, (57121141217/100000000000)⟩, ⟨134, false, (214149/250000)⟩, ⟨289, false, (77756149379/100000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨248, false, (34585970779/62500000000)⟩, ⟨89, false, (428049/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (120489/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 24, 29, 31, 34, 40, 55, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 93] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 35, [15, 54, 11], ⟨48, true, (206299/500000)⟩⟩, ⟨.polynomial 36, [7, 54, 11], ⟨49, true, (395201/1000000)⟩⟩, ⟨.polynomial 37, [15, 56, 42], ⟨18, true, (50877/125000)⟩⟩, ⟨.polynomial 81, [29, 27, 42], ⟨18, false, (85919/125000)⟩⟩, ⟨.polynomial 90, [24, 57, 13], ⟨89, true, (144687/200000)⟩⟩, ⟨.polynomial 91, [26, 19, 45], ⟨128, true, (552611/1000000)⟩⟩, ⟨.polynomial 42, [20, 7, 9], ⟨289, true, (21831/40000)⟩⟩, ⟨.polynomial 92, [37, 54, 19], ⟨146, false, (290513/500000)⟩⟩]
def state76 : List Endpoint := [⟨146, false, (290513/500000)⟩, ⟨289, true, (21831/40000)⟩, ⟨128, true, (552611/1000000)⟩, ⟨89, true, (144687/200000)⟩, ⟨18, false, (85919/125000)⟩, ⟨18, true, (50877/125000)⟩, ⟨49, true, (395201/1000000)⟩, ⟨48, true, (206299/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 45, [51, 16, 49], ⟨146, true, (93729/250000)⟩⟩, ⟨.polynomial 46, [52, 16, 48], ⟨148, true, (440057/1000000)⟩⟩, ⟨.polynomial 47, [10, 33], ⟨26, true, (4247/25000)⟩⟩, ⟨.polynomial 49, [30], ⟨123, true, (308093/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [48, 60, 65, 17, 29, 46], ⟨78, false, (123119/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [49, 61, 66, 18, 11, 62], ⟨479, true, (76671/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [50, 62, 67, 19, 9, 7], ⟨789, true, (245243/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [11, 55, 69, 28, 70, 3, 67], ⟨236, true, (61051/500000)⟩⟩]
def state77 : List Endpoint := [⟨236, true, (61051/500000)⟩, ⟨789, true, (245243/1000000)⟩, ⟨479, true, (76671/500000)⟩, ⟨78, false, (123119/250000)⟩, ⟨123, true, (308093/1000000)⟩, ⟨26, true, (4247/25000)⟩, ⟨148, true, (440057/1000000)⟩, ⟨146, true, (93729/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,7, false⟩, [3, 53, 70, 38, 3], ⟨67, false, (76619/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [4, 54, 71, 39, 17, 65, 48], ⟨269, false, (197017/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [5, 55, 72, 40, 17, 25], ⟨468, true, (31473/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [6, 56, 73, 41, 17, 5, 35], ⟨469, true, (208229/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [53, 1, 34, 70, 25, 26, 40], ⟨67, true, (99761/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [54, 2, 35, 71, 21, 19, 16], ⟨69, true, (55307/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [51, 25, 66, 67, 10, 16, 40], ⟨126, true, (352909/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [15, 64, 31, 66, 74, 0], ⟨127, true, (30583/200000)⟩⟩]
def state78 : List Endpoint := [⟨127, true, (30583/200000)⟩, ⟨126, true, (352909/1000000)⟩, ⟨69, true, (55307/125000)⟩, ⟨67, true, (99761/500000)⟩, ⟨469, true, (208229/1000000)⟩, ⟨468, true, (31473/250000)⟩, ⟨269, false, (197017/500000)⟩, ⟨67, false, (76619/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨127, true, (30583/200000)⟩, ⟨126, true, (352909/1000000)⟩, ⟨69, true, (55307/125000)⟩, ⟨67, true, (99761/500000)⟩, ⟨469, true, (208229/1000000)⟩, ⟨468, true, (31473/250000)⟩, ⟨269, false, (197017/500000)⟩, ⟨67, false, (76619/250000)⟩, ⟨236, true, (61051/500000)⟩, ⟨789, true, (245243/1000000)⟩, ⟨78, false, (123119/250000)⟩, ⟨26, true, (4247/25000)⟩, ⟨148, true, (440057/1000000)⟩, ⟨146, true, (93729/250000)⟩, ⟨289, true, (21831/40000)⟩, ⟨18, true, (50877/125000)⟩, ⟨29, true, (191413/500000)⟩, ⟨269, true, (25559/100000)⟩, ⟨38, true, (46903/250000)⟩, ⟨267, true, (22811/125000)⟩, ⟨478, true, (254057/1000000)⟩, ⟨268, true, (106797/1000000)⟩, ⟨46, true, (38779/200000)⟩, ⟨59, true, (306913/1000000)⟩, ⟨27, false, (59061/200000)⟩, ⟨189, false, (15844450297/25000000000)⟩, ⟨129, false, (126594377207/250000000000)⟩, ⟨89, false, (428049/500000)⟩, ⟨39, false, (204637286457/250000000000)⟩, ⟨29, false, (481304073441/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (49799225607/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 21, 24, 25, 26, 28, 31, 38, 39, 49, 51, 52, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 52, [22, 46, 5], ⟨48, true, (412787/1000000)⟩⟩, ⟨.polynomial 56, [4, 47, 31], ⟨78, true, (192761/500000)⟩⟩, ⟨.polynomial 94, [0, 47, 11], ⟨89, true, (144753/200000)⟩⟩, ⟨.polynomial 57, [11, 46, 43], ⟨234, true, (154051/500000)⟩⟩, ⟨.polynomial 1, [5, 25, 37], ⟨128, true, (276353/500000)⟩⟩, ⟨.polynomial 58, [5, 46, 36], ⟨129, true, (67783/200000)⟩⟩, ⟨.polynomial 68, [53, 3, 22, 24, 34], ⟨28, true, (6799/40000)⟩⟩, ⟨.polynomial 85, [18, 11, 9, 50, 13], ⟨46, true, (97101/500000)⟩⟩]
def state79 : List Endpoint := [⟨46, true, (97101/500000)⟩, ⟨28, true, (6799/40000)⟩, ⟨129, true, (67783/200000)⟩, ⟨128, true, (276353/500000)⟩, ⟨234, true, (154051/500000)⟩, ⟨89, true, (144753/200000)⟩, ⟨78, true, (192761/500000)⟩, ⟨48, true, (412787/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 86, [19, 38, 54, 27, 15], ⟨268, true, (4277/40000)⟩⟩, ⟨.polynomial 73, [8, 39, 55, 29, 19], ⟨468, true, (125927/1000000)⟩⟩, ⟨.polynomial 87, [55, 24, 7, 51, 39], ⟨789, true, (122653/500000)⟩⟩, ⟨.polynomial 25, [24, 52, 45, 53, 47, 28, 37], ⟨467, true, (37793/200000)⟩⟩, ⟨.polynomial 26, [48, 26, 44, 54, 24, 53, 38], ⟨478, true, (254223/1000000)⟩⟩, ⟨.polynomial 28, [54, 28, 58, 8, 29, 45, 38], ⟨27, true, (49251/250000)⟩⟩, ⟨.polynomial 30, [55, 60, 59, 5, 30, 44, 38], ⟨689, true, (45881/250000)⟩⟩, ⟨.polynomial 34, [1, 60, 56], ⟨29, true, (95751/250000)⟩⟩]
def state80 : List Endpoint := [⟨29, true, (95751/250000)⟩, ⟨689, true, (45881/250000)⟩, ⟨27, true, (49251/250000)⟩, ⟨478, true, (254223/1000000)⟩, ⟨467, true, (37793/200000)⟩, ⟨789, true, (122653/500000)⟩, ⟨468, true, (125927/1000000)⟩, ⟨268, true, (4277/40000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 35, [8, 62, 6], ⟨48, true, (413129/1000000)⟩⟩, ⟨.polynomial 90, [15, 62, 6], ⟨89, true, (180957/250000)⟩⟩, ⟨.polynomial 82, [61, 9, 8], ⟨248, true, (81463/250000)⟩⟩, ⟨.polynomial 91, [20, 10, 52], ⟨128, true, (276417/500000)⟩⟩, ⟨.polynomial 99, [58, 57, 5], ⟨389, true, (92381/250000)⟩⟩, ⟨.polynomial 45, [57, 9, 55], ⟨146, true, (74993/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [51, 63, 67, 8, 15, 49], ⟨78, false, (7694/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [0, 53, 69, 26, 6, 10], ⟨468, true, (126039/1000000)⟩⟩]
def state81 : List Endpoint := [⟨468, true, (126039/1000000)⟩, ⟨78, false, (7694/15625)⟩, ⟨146, true, (74993/200000)⟩, ⟨389, true, (92381/250000)⟩, ⟨128, true, (276417/500000)⟩, ⟨248, true, (81463/250000)⟩, ⟨89, true, (180957/250000)⟩, ⟨48, true, (413129/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-95751/250000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-180957/250000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-306913/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-154051/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-81463/250000),[])]
def factor7 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-276417/500000),[])]
def factor8 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-67783/200000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-92381/250000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-126039/1000000),[])]
def factor13 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-74993/200000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-192761/500000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation30
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor31 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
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
  · have he := hb (⟨29, true, (95751/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((95751/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (180957/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((180957/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (306913/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((306913/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (154051/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((154051/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (81463/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((81463/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (276417/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((276417/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (67783/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((67783/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨389, true, (92381/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((92381/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (126039/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((126039/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (74993/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((74993/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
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
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (192761/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((192761/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation30.terms (by simpa [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((89113/500000),(385551/1000000)), ((304549/1000000),(418743/1000000)), ((134649/200000),(206589/250000)), ((172531/250000),(412853/500000)), ((669521/1000000),(206589/250000)), ((172531/250000),(412853/500000)), ((317137/500000),(162073/200000)), ((262471/1000000),(444353/1000000)), ((3623/15625),(374599/1000000)), ((565721/1000000),(740807/1000000)), ((112887/125000),1), ((89113/500000),(5736/15625)), ((11711/40000),(479917/1000000)), ((111649/125000),1)]

def box0 : Box := [((71981/500000),(208357/500000)), ((276099/1000000),(453917/1000000)), ((31789/50000),(434773/500000)), ((120489/200000),(214149/250000)), ((147963/250000),(434773/500000)), ((120489/200000),(214149/250000)), ((34059/62500),(838711/1000000)), ((47087/200000),(4027/8000)), ((11809/62500),(408109/1000000)), ((62697/125000),(382173/500000)), ((845519/1000000),1), ((156711/1000000),(87947/200000)), ((22103/100000),(511019/1000000)), ((867759/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(71981/500000)⟩, ⟨1,1,true,(276099/1000000)⟩, ⟨2,0,false,(208357/500000)⟩, ⟨2,10,true,(845519/1000000)⟩, ⟨2,13,true,(867759/1000000)⟩, ⟨3,12,false,(511019/1000000)⟩, ⟨4,11,true,(156711/1000000)⟩, ⟨5,2,true,(31789/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((71981/500000),(208357/500000)), ((276099/1000000),(453917/1000000)), ((31789/50000),(433561/500000)), ((151711/250000),(214149/250000)), ((147963/250000),(434773/500000)), ((30433/50000),(846173/1000000)), ((34059/62500),(163983/200000)), ((47087/200000),(4027/8000)), ((11809/62500),(408109/1000000)), ((62697/125000),(382173/500000)), ((170917/200000),1), ((156711/1000000),(406463/1000000)), ((132487/500000),(511019/1000000)), ((867759/1000000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(151711/250000)⟩, ⟨6,11,false,(406463/1000000)⟩, ⟨7,5,true,(30433/50000)⟩, ⟨8,12,true,(132487/500000)⟩, ⟨9,2,false,(433561/500000)⟩, ⟨10,10,true,(170917/200000)⟩, ⟨11,5,false,(846173/1000000)⟩, ⟨12,6,false,(163983/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((71981/500000),(208357/500000)), ((276099/1000000),(453917/1000000)), ((31789/50000),(433561/500000)), ((151711/250000),(846173/1000000)), ((147963/250000),(434773/500000)), ((30433/50000),(846173/1000000)), ((590793/1000000),(163983/200000)), ((243909/1000000),(239877/500000)), ((24749/125000),(50521/125000)), ((66501/125000),(757427/1000000)), ((170917/200000),1), ((156711/1000000),(406463/1000000)), ((132487/500000),(511019/1000000)), ((867759/1000000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(239877/500000)⟩, ⟨14,9,false,(757427/1000000)⟩, ⟨15,7,true,(243909/1000000)⟩, ⟨16,8,true,(24749/125000)⟩, ⟨17,6,true,(590793/1000000)⟩, ⟨18,8,false,(50521/125000)⟩, ⟨19,9,true,(66501/125000)⟩, ⟨20,3,false,(846173/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((78677/500000),(208357/500000)), ((276099/1000000),(453917/1000000)), ((31789/50000),(864987/1000000)), ((151711/250000),(211251/250000)), ((151711/250000),(864987/1000000)), ((30433/50000),(211251/250000)), ((590793/1000000),(163983/200000)), ((243909/1000000),(239877/500000)), ((24749/125000),(50521/125000)), ((66501/125000),(757427/1000000)), ((170917/200000),1), ((78677/500000),(406463/1000000)), ((132487/500000),(511019/1000000)), ((867759/1000000),1)]
def cutGroup3 : List Cut := [⟨21,4,false,(433561/500000)⟩, ⟨22,0,true,(78677/500000)⟩, ⟨23,11,true,(78677/500000)⟩, ⟨24,2,false,(864987/1000000)⟩, ⟨25,4,false,(864987/1000000)⟩, ⟨26,3,false,(211251/250000)⟩, ⟨27,5,false,(211251/250000)⟩, ⟨28,4,true,(151711/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((39481/250000),(200173/500000)), ((145773/500000),(887/2000)), ((31789/50000),(864987/1000000)), ((324799/500000),(211251/250000)), ((151711/250000),(864987/1000000)), ((324799/500000),(211251/250000)), ((590793/1000000),(163983/200000)), ((243909/1000000),(239877/500000)), ((24749/125000),(50521/125000)), ((66501/125000),(757427/1000000)), ((859229/1000000),1), ((78677/500000),(406463/1000000)), ((132487/500000),(511019/1000000)), ((44073/50000),1)]
def cutGroup4 : List Cut := [⟨29,1,false,(887/2000)⟩, ⟨29,3,true,(324799/500000)⟩, ⟨30,5,true,(324799/500000)⟩, ⟨0,0,true,(39481/250000)⟩, ⟨1,1,true,(145773/500000)⟩, ⟨2,0,false,(200173/500000)⟩, ⟨2,10,true,(859229/1000000)⟩, ⟨2,13,true,(44073/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((39481/250000),(200173/500000)), ((145773/500000),(887/2000)), ((328081/500000),(53023/62500)), ((324799/500000),(211251/250000)), ((125889/200000),(864987/1000000)), ((324799/500000),(211251/250000)), ((590793/1000000),(163983/200000)), ((243909/1000000),(239877/500000)), ((24749/125000),(50521/125000)), ((66501/125000),(757427/1000000)), ((859229/1000000),1), ((81089/500000),(385057/1000000)), ((113/400),(125129/250000)), ((44073/50000),1)]
def cutGroup5 : List Cut := [⟨3,4,true,(125889/200000)⟩, ⟨3,12,false,(125129/250000)⟩, ⟨4,11,true,(81089/500000)⟩, ⟨5,2,true,(328081/500000)⟩, ⟨6,11,false,(385057/1000000)⟩, ⟨8,12,true,(113/400)⟩, ⟨9,2,false,(431901/500000)⟩, ⟨10,2,false,(53023/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((39481/250000),(200173/500000)), ((145773/500000),(887/2000)), ((328081/500000),(53023/62500)), ((324799/500000),(211251/250000)), ((125889/200000),(864987/1000000)), ((324799/500000),(42017/50000)), ((614087/1000000),(101927/125000)), ((253437/1000000),(469179/1000000)), ((54279/250000),(50521/125000)), ((66501/125000),(374613/500000)), ((220451/250000),1), ((81089/500000),(385057/1000000)), ((113/400),(125129/250000)), ((44073/50000),1)]
def cutGroup6 : List Cut := [⟨10,10,true,(220451/250000)⟩, ⟨11,5,false,(42017/50000)⟩, ⟨12,6,false,(101927/125000)⟩, ⟨13,7,false,(469179/1000000)⟩, ⟨14,9,false,(374613/500000)⟩, ⟨15,7,true,(253437/1000000)⟩, ⟨16,8,true,(54279/250000)⟩, ⟨17,6,true,(614087/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((167019/1000000),(200173/500000)), ((145773/500000),(887/2000)), ((328081/500000),(53023/62500)), ((324799/500000),(835651/1000000)), ((125889/200000),(53023/62500)), ((324799/500000),(42017/50000)), ((614087/1000000),(101927/125000)), ((253437/1000000),(467757/1000000)), ((54279/250000),(196609/500000)), ((544369/1000000),(374613/500000)), ((220451/250000),1), ((167019/1000000),(385057/1000000)), ((113/400),(125129/250000)), ((44073/50000),1)]
def cutGroup7 : List Cut := [⟨18,8,false,(196609/500000)⟩, ⟨19,9,true,(544369/1000000)⟩, ⟨31,7,false,(467757/1000000)⟩, ⟨20,3,false,(42017/50000)⟩, ⟨21,4,false,(53023/62500)⟩, ⟨22,0,true,(167019/1000000)⟩, ⟨23,11,true,(167019/1000000)⟩, ⟨26,3,false,(835651/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((167019/1000000),(385551/1000000)), ((304549/1000000),(432389/1000000)), ((328081/500000),(53023/62500)), ((669521/1000000),(835651/1000000)), ((324799/500000),(53023/62500)), ((669521/1000000),(835651/1000000)), ((614087/1000000),(101927/125000)), ((253437/1000000),(467757/1000000)), ((54279/250000),(196609/500000)), ((544369/1000000),(374613/500000)), ((220451/250000),1), ((167019/1000000),(385057/1000000)), ((113/400),(125129/250000)), ((890847/1000000),1)]
def cutGroup8 : List Cut := [⟨27,5,false,(835651/1000000)⟩, ⟨28,4,true,(324799/500000)⟩, ⟨29,1,false,(432389/1000000)⟩, ⟨29,3,true,(669521/1000000)⟩, ⟨30,5,true,(669521/1000000)⟩, ⟨1,1,true,(304549/1000000)⟩, ⟨2,0,false,(385551/1000000)⟩, ⟨2,13,true,(890847/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((167019/1000000),(385551/1000000)), ((304549/1000000),(432389/1000000)), ((134649/200000),(206589/250000)), ((669521/1000000),(835651/1000000)), ((650951/1000000),(53023/62500)), ((669521/1000000),(835651/1000000)), ((614087/1000000),(101927/125000)), ((253437/1000000),(467757/1000000)), ((54279/250000),(196609/500000)), ((544369/1000000),(374613/500000)), ((112887/125000),1), ((42753/250000),(5736/15625)), ((11711/40000),(479917/1000000)), ((890847/1000000),1)]
def cutGroup9 : List Cut := [⟨3,4,true,(650951/1000000)⟩, ⟨3,12,false,(479917/1000000)⟩, ⟨4,11,true,(42753/250000)⟩, ⟨5,2,true,(134649/200000)⟩, ⟨6,11,false,(5736/15625)⟩, ⟨8,12,true,(11711/40000)⟩, ⟨10,2,false,(206589/250000)⟩, ⟨10,10,true,(112887/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((167019/1000000),(385551/1000000)), ((304549/1000000),(432389/1000000)), ((134649/200000),(206589/250000)), ((669521/1000000),(835651/1000000)), ((650951/1000000),(53023/62500)), ((669521/1000000),(208153/250000)), ((614087/1000000),(162073/200000)), ((262471/1000000),(228433/500000)), ((3623/15625),(196609/500000)), ((277267/500000),(740807/1000000)), ((112887/125000),1), ((42753/250000),(5736/15625)), ((11711/40000),(479917/1000000)), ((111649/125000),1)]
def cutGroup10 : List Cut := [⟨11,5,false,(208153/250000)⟩, ⟨11,13,true,(111649/125000)⟩, ⟨12,6,false,(162073/200000)⟩, ⟨32,7,false,(228433/500000)⟩, ⟨33,9,true,(277267/500000)⟩, ⟨14,9,false,(740807/1000000)⟩, ⟨15,7,true,(262471/1000000)⟩, ⟨16,8,true,(3623/15625)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((89113/500000),(385551/1000000)), ((304549/1000000),(432389/1000000)), ((134649/200000),(206589/250000)), ((669521/1000000),(208153/250000)), ((650951/1000000),(206589/250000)), ((669521/1000000),(208153/250000)), ((317137/500000),(162073/200000)), ((262471/1000000),(444353/1000000)), ((3623/15625),(374599/1000000)), ((565721/1000000),(740807/1000000)), ((112887/125000),1), ((89113/500000),(5736/15625)), ((11711/40000),(479917/1000000)), ((111649/125000),1)]
def cutGroup11 : List Cut := [⟨17,6,true,(317137/500000)⟩, ⟨18,8,false,(374599/1000000)⟩, ⟨34,9,true,(565721/1000000)⟩, ⟨31,7,false,(444353/1000000)⟩, ⟨20,3,false,(208153/250000)⟩, ⟨21,4,false,(206589/250000)⟩, ⟨22,0,true,(89113/500000)⟩, ⟨23,11,true,(89113/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨26,3,false,(412853/500000)⟩, ⟨27,5,false,(412853/500000)⟩, ⟨28,4,true,(669521/1000000)⟩, ⟨29,1,false,(418743/1000000)⟩, ⟨29,3,true,(172531/250000)⟩, ⟨30,5,true,(172531/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-71418539247/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-105348516561/500000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-3057675431/200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1468817041/5000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-10436759319/62500000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-335590529871/1000000000000))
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
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-34406940611/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-34105581203/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-258651009797/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-82591202777/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((28585847227/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-16532771453/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-281876272057/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-73971808683/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    apply Bracket.fact_intro (3,7,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 true
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((7553310629/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-166330119173/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-86360338503/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-14043310769/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-247195959087/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,7,8) true) :: tb18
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

def seeds : List Endpoint := [⟨189, false, (277772276233/500000000000)⟩, ⟨568, false, (35739434893/125000000000)⟩, ⟨149, false, (77469/250000)⟩, ⟨148, false, (16187/25000)⟩, ⟨145, false, (77469/250000)⟩, ⟨389, false, (1457584559/3125000000)⟩, ⟨138, false, (51695449651/100000000000)⟩, ⟨349, false, (32045568091/50000000000)⟩, ⟨134, false, (412853/500000)⟩, ⟨289, false, (10933957539/15625000000)⟩, ⟨129, false, (117313684711/250000000000)⟩, ⟨248, false, (11257265337/25000000000)⟩, ⟨234, false, (215429585371/500000000000)⟩, ⟨89, false, (410887/500000)⟩, ⟨18, false, (16187/25000)⟩, ⟨59, false, (219241496347/500000000000)⟩, ⟨58, false, (410887/500000)⟩, ⟨48, false, (16187/25000)⟩, ⟨14, false, (16187/25000)⟩, ⟨35, false, (206589/250000)⟩, ⟨29, false, (221164348437/500000000000)⟩, ⟨28, false, (379932984597/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (8399860533/50000000000)⟩, ⟨478, true, (47490470677/250000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (87147/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (83771258857/125000000000)⟩, ⟨349, true, (98545825021/250000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (43411/250000)⟩, ⟨289, true, (10254075117/25000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (5340677307/40000000000)⟩, ⟨126, true, (258651009797/1000000000000)⟩, ⟨125, true, (34776558533/62500000000)⟩, ⟨249, true, (937324727/2000000000)⟩, ⟨247, true, (335590529871/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (172531/250000)⟩, ⟨245, true, (122344250111/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (21954742281/125000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (96591367501/500000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (304573/1000000)⟩, ⟨45, true, (12536213741/50000000000)⟩, ⟨37, true, (105348516561/500000000000)⟩, ⟨34, true, (52285876901/100000000000)⟩, ⟨28, true, (10059699231/62500000000)⟩, ⟨27, true, (72134537401/500000000000)⟩, ⟨26, true, (138700848429/1000000000000)⟩, ⟨24, true, (167062012001/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (277772276233/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((277772276233/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (35739434893/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((35739434893/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (77469/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((77469/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (16187/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((16187/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (77469/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((77469/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (1457584559/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((1457584559/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (51695449651/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((51695449651/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (32045568091/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((32045568091/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (412853/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((412853/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (10933957539/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((10933957539/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (117313684711/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((117313684711/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (11257265337/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((11257265337/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (215429585371/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((215429585371/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (410887/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((410887/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (16187/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((16187/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (219241496347/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((219241496347/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (410887/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((410887/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (16187/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((16187/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (16187/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((16187/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (206589/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((206589/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (221164348437/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((221164348437/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (379932984597/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((379932984597/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,8,9) false (8399860533/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 true
              [(1,[10, 13]), (-1,[3, 10]), (-1,[13]), (-1,[11, 12]), (1,[11]), (1,[3, 12])] ((-8399860533/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,7,8) true (47490470677/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-47490470677/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (87147/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-87147/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (83771258857/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-83771258857/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (98545825021/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-98545825021/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (43411/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-43411/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (10254075117/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-10254075117/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,7) true (5340677307/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 7 false
              [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7])] ((-5340677307/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (258651009797/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-258651009797/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (34776558533/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-34776558533/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (937324727/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-937324727/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,7) true (335590529871/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-335590529871/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (172531/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-172531/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (122344250111/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-122344250111/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (21954742281/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-21954742281/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (96591367501/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-96591367501/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (304573/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-304573/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12536213741/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12536213741/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (105348516561/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-105348516561/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (52285876901/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-52285876901/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (10059699231/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-10059699231/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (72134537401/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-72134537401/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (138700848429/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-138700848429/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (167062012001/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-167062012001/500000000000))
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
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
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
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,3,6⟩
def clause : Clause := [[(-1,[24, 346]), (-1,[34, 246]), (1,[46, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(-1,[46, 168]), (1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(1,[27, 479]), (-1,[47, 279]), (-1,[79, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(1,[27, 179]), (-1,[17, 279]), (-1,[79, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,5,7⟩
def clause : Clause := [[(1,[29, 579]), (-1,[59, 279]), (-1,[79, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(1,[67, 248]), (-1,[678, 24]), (-1,[78, 246]), (-1,[68, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (-1,[178, 249]), (1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 5 0 2 7 9
def clause : Clause := [[(-1,[27, 459]), (-1,[279, 45]), (-1,[79, 245]), (1,[29, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 6 0 2 7 9
def clause : Clause := [[(1,[27, 169]), (-1,[279, 16]), (-1,[79, 126]), (-1,[29, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 0 2 7 9
def clause : Clause := [[(1,[27, 689]), (-1,[279, 68]), (-1,[79, 268]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (-1,[457, 68]), (-1,[57, 468]), (1,[47, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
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
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,0,4,6,9⟩
def clause : Clause := [[(1,[24, 269]), (-1,[26, 249]), (-1,[29, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(-1,[26, 469]), (1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,0,4,7,8⟩
def clause : Clause := [[(-1,[46, 678]), (1,[67, 468]), (-1,[68, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨9,4,5,1,8⟩
def clause : Clause := [[(-1,[459, 189]), (1,[149, 589]), (-1,[489, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 6 4 5 8 9
def clause : Clause := [[(-1,[458, 69]), (-1,[589, 46]), (1,[489, 56]), (-1,[459, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 7 2 4 6 8
def clause : Clause := [[(-1,[246, 78]), (-1,[468, 27]), (-1,[268, 47]), (1,[248, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (1,[589, 47]), (-1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 6 0 5 8 9
def clause : Clause := [[(1,[58, 469]), (-1,[589, 46]), (-1,[89, 456]), (-1,[59, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by simpa [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [70, 59, 44], ⟨29, true, (330269/1000000)⟩⟩, ⟨.polynomial 0, [21, 60, 45], ⟨27, false, (256329/1000000)⟩⟩, ⟨.polynomial 1, [64, 63, 27], ⟨18, true, (189591/500000)⟩⟩, ⟨.polynomial 1, [17, 64, 28], ⟨16, false, (11537/25000)⟩⟩, ⟨.polynomial 2, [51, 49, 29], ⟨128, true, (444651/1000000)⟩⟩, ⟨.polynomial 3, [15, 49, 28], ⟨127, false, (56651/200000)⟩⟩, ⟨.polynomial 4, [52, 51, 28], ⟨278, true, (79879/250000)⟩⟩, ⟨.polynomial 5, [12, 42, 41], ⟨689, false, (70107/250000)⟩⟩]
def state0 : List Endpoint := [⟨689, false, (70107/250000)⟩, ⟨278, true, (79879/250000)⟩, ⟨127, false, (56651/200000)⟩, ⟨128, true, (444651/1000000)⟩, ⟨16, false, (11537/25000)⟩, ⟨18, true, (189591/500000)⟩, ⟨27, false, (256329/1000000)⟩, ⟨29, true, (330269/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [38, 37, 32], ⟨148, true, (375961/1000000)⟩⟩, ⟨.polynomial 7, [9, 33, 32], ⟨789, false, (73909/200000)⟩⟩, ⟨.polynomial 8, [78, 74, 77, 76, 29], ⟨47, true, (122771/1000000)⟩⟩, ⟨.polynomial 9, [83, 51, 79, 62, 23], ⟨46, true, (184977/1000000)⟩⟩, ⟨.polynomial 10, [63, 51, 61, 52, 24], ⟨469, true, (186243/1000000)⟩⟩, ⟨.polynomial 11, [66, 40, 61, 44, 17], ⟨259, true, (24043/100000)⟩⟩, ⟨.polynomial 12, [79, 38, 11, 44, 17], ⟨17, true, (9821/100000)⟩⟩, ⟨.polynomial 13, [67, 41, 62, 45, 9], ⟨146, true, (311507/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (311507/1000000)⟩, ⟨17, true, (9821/100000)⟩, ⟨259, true, (24043/100000)⟩, ⟨469, true, (186243/1000000)⟩, ⟨46, true, (184977/1000000)⟩, ⟨47, true, (122771/1000000)⟩, ⟨789, false, (73909/200000)⟩, ⟨148, true, (375961/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [68, 40, 11, 46, 19], ⟨127, true, (10187/62500)⟩⟩, ⟨.polynomial 15, [58, 41, 54, 47, 20], ⟨137, true, (27951/200000)⟩⟩, ⟨.polynomial 16, [6, 43, 79, 2, 14], ⟨468, true, (50027/500000)⟩⟩, ⟨.polynomial 17, [8, 63, 78, 69, 17], ⟨479, true, (1663/10000)⟩⟩, ⟨.polynomial 18, [5, 64, 79, 3, 18], ⟨179, true, (94767/1000000)⟩⟩, ⟨.polynomial 19, [81, 65, 80, 14, 11], ⟨27, true, (150623/1000000)⟩⟩, ⟨.polynomial 19, [82, 66, 81, 15, 20], ⟨789, true, (4343/20000)⟩⟩, ⟨.polynomial 20, [84, 0, 81, 45, 15], ⟨78, true, (30217/100000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (30217/100000)⟩, ⟨789, true, (4343/20000)⟩, ⟨27, true, (150623/1000000)⟩, ⟨179, true, (94767/1000000)⟩, ⟨479, true, (1663/10000)⟩, ⟨468, true, (50027/500000)⟩, ⟨137, true, (27951/200000)⟩, ⟨127, true, (10187/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [87, 68, 83, 10, 44], ⟨579, true, (10921/100000)⟩⟩, ⟨.polynomial 22, [84, 68, 83, 69, 45], ⟨789, true, (232151/1000000)⟩⟩, ⟨.polynomial 23, [77, 84, 13, 95, 75, 87, 43], ⟨269, true, (42659/200000)⟩⟩, ⟨.polynomial 24, [52, 99, 88, 79, 24, 78, 38], ⟨16, true, (57971/200000)⟩⟩, ⟨.polynomial 25, [50, 100, 4, 79, 89, 78, 39], ⟨67, true, (100363/500000)⟩⟩, ⟨.polynomial 26, [71, 76, 62, 84, 67, 80, 37], ⟨256, true, (74753/500000)⟩⟩, ⟨.polynomial 27, [14, 74, 56, 79, 60, 3, 40], ⟨467, true, (196891/1000000)⟩⟩, ⟨.polynomial 28, [61, 74, 55, 80, 22, 75, 41], ⟨478, true, (248681/1000000)⟩⟩]
def state3 : List Endpoint := [⟨478, true, (248681/1000000)⟩, ⟨467, true, (196891/1000000)⟩, ⟨256, true, (74753/500000)⟩, ⟨67, true, (100363/500000)⟩, ⟨16, true, (57971/200000)⟩, ⟨269, true, (42659/200000)⟩, ⟨789, true, (232151/1000000)⟩, ⟨579, true, (10921/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨478, true, (248681/1000000)⟩, ⟨467, true, (196891/1000000)⟩, ⟨256, true, (74753/500000)⟩, ⟨67, true, (100363/500000)⟩, ⟨16, true, (57971/200000)⟩, ⟨789, true, (232151/1000000)⟩, ⟨579, true, (10921/100000)⟩, ⟨27, true, (150623/1000000)⟩, ⟨179, true, (94767/1000000)⟩, ⟨479, true, (1663/10000)⟩, ⟨468, true, (50027/500000)⟩, ⟨137, true, (27951/200000)⟩, ⟨127, true, (10187/62500)⟩, ⟨17, true, (9821/100000)⟩, ⟨148, true, (375961/1000000)⟩, ⟨128, true, (444651/1000000)⟩, ⟨18, true, (189591/500000)⟩, ⟨27, false, (256329/1000000)⟩, ⟨29, true, (330269/1000000)⟩, ⟨189, false, (277772276233/500000000000)⟩, ⟨568, false, (35739434893/125000000000)⟩, ⟨149, false, (77469/250000)⟩, ⟨389, false, (1457584559/3125000000)⟩, ⟨138, false, (51695449651/100000000000)⟩, ⟨349, false, (32045568091/50000000000)⟩, ⟨134, false, (412853/500000)⟩, ⟨289, false, (10933957539/15625000000)⟩, ⟨129, false, (117313684711/250000000000)⟩, ⟨248, false, (11257265337/25000000000)⟩, ⟨89, false, (410887/500000)⟩, ⟨59, false, (219241496347/500000000000)⟩, ⟨58, false, (410887/500000)⟩, ⟨48, false, (16187/25000)⟩, ⟨14, false, (16187/25000)⟩, ⟨29, false, (221164348437/500000000000)⟩, ⟨28, false, (379932984597/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (8399860533/50000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (98545825021/250000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (258651009797/1000000000000)⟩, ⟨249, true, (937324727/2000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (172531/250000)⟩, ⟨245, true, (122344250111/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (21954742281/125000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (12536213741/50000000000)⟩, ⟨28, true, (10059699231/62500000000)⟩, ⟨26, true, (138700848429/1000000000000)⟩, ⟨24, true, (167062012001/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13, 14, 15, 17, 23, 27, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 45, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 71, 72, 73, 76, 77, 79, 81, 83, 84, 85, 86, 88, 89, 90, 91, 93, 96, 98, 101, 103, 104, 105] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [7, 43, 51, 65, 62, 57, 34], ⟨457, true, (135829/1000000)⟩⟩, ⟨.polynomial 30, [52, 5, 63, 54, 19, 40, 18], ⟨169, true, (19927/62500)⟩⟩, ⟨.polynomial 31, [53, 18, 64, 17, 20, 39, 21], ⟨27, true, (483/2500)⟩⟩, ⟨.polynomial 31, [54, 19, 65, 18, 21, 40, 20], ⟨189, true, (16749/40000)⟩⟩, ⟨.polynomial 32, [53, 0, 49, 18, 52, 42, 27], ⟨469, true, (213877/1000000)⟩⟩, ⟨.polynomial 33, [65, 44, 61, 52, 64, 6, 30], ⟨267, true, (75517/500000)⟩⟩, ⟨.polynomial 34, [57, 69, 68, 58, 24, 42, 23], ⟨689, true, (18731/100000)⟩⟩, ⟨.polynomial 35, [72, 43, 6, 70, 71, 17, 27], ⟨47, true, (158279/1000000)⟩⟩]
def state4 : List Endpoint := [⟨47, true, (158279/1000000)⟩, ⟨689, true, (18731/100000)⟩, ⟨267, true, (75517/500000)⟩, ⟨469, true, (213877/1000000)⟩, ⟨189, true, (16749/40000)⟩, ⟨27, true, (483/2500)⟩, ⟨169, true, (19927/62500)⟩, ⟨457, true, (135829/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [68, 6, 64, 53, 67, 3, 33], ⟨269, true, (115477/500000)⟩⟩, ⟨.polynomial 37, [77, 2, 64, 70, 76, 50, 35], ⟨46, true, (107483/500000)⟩⟩, ⟨.polynomial 38, [7, 72, 61], ⟨29, true, (237/625)⟩⟩, ⟨.polynomial 39, [1, 74, 21], ⟨48, true, (20401/50000)⟩⟩, ⟨.polynomial 40, [4, 74, 21], ⟨49, true, (417579/1000000)⟩⟩, ⟨.polynomial 41, [77, 75, 19], ⟨59, true, (29521/100000)⟩⟩, ⟨.polynomial 42, [18, 77, 52], ⟨18, true, (95171/200000)⟩⟩, ⟨.polynomial 43, [18, 78, 51], ⟨78, true, (193363/500000)⟩⟩]
def state5 : List Endpoint := [⟨78, true, (193363/500000)⟩, ⟨18, true, (95171/200000)⟩, ⟨59, true, (29521/100000)⟩, ⟨49, true, (417579/1000000)⟩, ⟨48, true, (20401/50000)⟩, ⟨29, true, (237/625)⟩, ⟨46, true, (107483/500000)⟩, ⟨269, true, (115477/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [79, 45, 9], ⟨69, false, (67683/125000)⟩⟩, ⟨.polynomial 45, [1, 79, 22], ⟨89, true, (711877/1000000)⟩⟩, ⟨.polynomial 46, [73, 70, 28], ⟨248, true, (143027/500000)⟩⟩, ⟨.polynomial 47, [31, 70, 27], ⟨129, true, (350759/1000000)⟩⟩, ⟨.polynomial 48, [14, 72, 56], ⟨278, true, (168517/500000)⟩⟩, ⟨.polynomial 49, [73, 12, 14], ⟨289, true, (15977/31250)⟩⟩, ⟨.polynomial 50, [71, 67, 17], ⟨349, true, (399877/1000000)⟩⟩, ⟨.polynomial 51, [65, 24, 62], ⟨146, true, (382891/1000000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (382891/1000000)⟩, ⟨349, true, (399877/1000000)⟩, ⟨289, true, (15977/31250)⟩, ⟨278, true, (168517/500000)⟩, ⟨129, true, (350759/1000000)⟩, ⟨248, true, (143027/500000)⟩, ⟨89, true, (711877/1000000)⟩, ⟨69, false, (67683/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [66, 24, 61], ⟨148, true, (434681/1000000)⟩⟩, ⟨.polynomial 53, [14, 8], ⟨26, true, (178493/1000000)⟩⟩, ⟨.polynomial 54, [1, 45], ⟨489, true, (1589/8000)⟩⟩, ⟨.polynomial 55, [87], ⟨123, true, (279/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [62, 79, 90, 25, 94, 57], ⟨78, false, (55297/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,8, true⟩, [63, 80, 91, 26, 64, 55], ⟨278, false, (485399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [64, 81, 92, 27, 95, 87, 73], ⟨457, true, (79027/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [65, 82, 93, 28, 19, 12, 4], ⟨478, true, (32629/125000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (32629/125000)⟩, ⟨457, true, (79027/500000)⟩, ⟨278, false, (485399/1000000)⟩, ⟨78, false, (55297/125000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (1589/8000)⟩, ⟨26, true, (178493/1000000)⟩, ⟨148, true, (434681/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨478, true, (32629/125000)⟩, ⟨457, true, (79027/500000)⟩, ⟨278, false, (485399/1000000)⟩, ⟨78, false, (55297/125000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (1589/8000)⟩, ⟨26, true, (178493/1000000)⟩, ⟨146, true, (382891/1000000)⟩, ⟨349, true, (399877/1000000)⟩, ⟨289, true, (15977/31250)⟩, ⟨278, true, (168517/500000)⟩, ⟨129, true, (350759/1000000)⟩, ⟨89, true, (711877/1000000)⟩, ⟨78, true, (193363/500000)⟩, ⟨18, true, (95171/200000)⟩, ⟨59, true, (29521/100000)⟩, ⟨49, true, (417579/1000000)⟩, ⟨48, true, (20401/50000)⟩, ⟨29, true, (237/625)⟩, ⟨46, true, (107483/500000)⟩, ⟨269, true, (115477/500000)⟩, ⟨47, true, (158279/1000000)⟩, ⟨27, true, (483/2500)⟩, ⟨256, true, (74753/500000)⟩, ⟨67, true, (100363/500000)⟩, ⟨179, true, (94767/1000000)⟩, ⟨468, true, (50027/500000)⟩, ⟨137, true, (27951/200000)⟩, ⟨127, true, (10187/62500)⟩, ⟨17, true, (9821/100000)⟩, ⟨27, false, (256329/1000000)⟩, ⟨149, false, (77469/250000)⟩, ⟨389, false, (1457584559/3125000000)⟩, ⟨349, false, (32045568091/50000000000)⟩, ⟨134, false, (412853/500000)⟩, ⟨289, false, (10933957539/15625000000)⟩, ⟨129, false, (117313684711/250000000000)⟩, ⟨248, false, (11257265337/25000000000)⟩, ⟨89, false, (410887/500000)⟩, ⟨59, false, (219241496347/500000000000)⟩, ⟨58, false, (410887/500000)⟩, ⟨48, false, (16187/25000)⟩, ⟨14, false, (16187/25000)⟩, ⟨29, false, (221164348437/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (937324727/2000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (172531/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (12536213741/50000000000)⟩, ⟨28, true, (10059699231/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 34, 35, 40, 42, 43, 44, 45, 49, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 81, 82, 83, 86, 87, 88, 90, 92, 94, 95, 96, 97, 98, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [43, 56, 62, 22, 16, 57], ⟨479, true, (186333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [44, 57, 63, 23, 13, 10], ⟨789, true, (128583/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [44, 51, 31, 23, 17, 52, 50], ⟨579, true, (30511/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [44, 29, 66, 22, 70, 64, 63], ⟨236, true, (23943/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [43, 1, 66, 68, 10, 27, 24], ⟨267, true, (2732/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [8, 49, 68, 29, 69, 45], ⟨56, false, (456703/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,7, false⟩, [9, 50, 69, 30, 9], ⟨67, false, (32047/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,8, false⟩, [10, 51, 70, 31, 73, 17], ⟨268, true, (104691/1000000)⟩⟩]
def state8 : List Endpoint := [⟨268, true, (104691/1000000)⟩, ⟨67, false, (32047/125000)⟩, ⟨56, false, (456703/1000000)⟩, ⟨267, true, (2732/15625)⟩, ⟨236, true, (23943/200000)⟩, ⟨579, true, (30511/250000)⟩, ⟨789, true, (128583/500000)⟩, ⟨479, true, (186333/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [11, 52, 71, 32, 26, 64, 43], ⟨269, false, (306279/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [12, 53, 72, 33, 74, 10, 60], ⟨456, true, (69917/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [13, 54, 73, 34, 27, 10], ⟨468, true, (140653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [14, 55, 74, 35, 27, 10, 16], ⟨469, true, (60131/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [15, 56, 75, 36, 24, 10], ⟨689, true, (5093/25000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, false⟩, [51, 11, 75, 26, 79, 31], ⟨27, true, (98333/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [51, 3, 6, 72, 0, 35, 27], ⟨67, true, (217451/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [52, 4, 7, 73, 71, 14, 13], ⟨679, true, (29721/200000)⟩⟩]
def state9 : List Endpoint := [⟨679, true, (29721/200000)⟩, ⟨67, true, (217451/1000000)⟩, ⟨27, true, (98333/500000)⟩, ⟨689, true, (5093/25000)⟩, ⟨469, true, (60131/250000)⟩, ⟨468, true, (140653/1000000)⟩, ⟨456, true, (69917/500000)⟩, ⟨269, false, (306279/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [52, 41, 72, 44, 77, 71, 24], ⟨347, true, (403233/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [53, 42, 73, 45, 75, 24, 5], ⟨467, true, (201693/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [20, 62, 10, 13, 75, 17, 23], ⟨469, true, (244853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [53, 68, 46, 2, 80, 23], ⟨237, true, (183471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [53, 1, 72, 74, 24, 79, 31], ⟨126, true, (349069/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [53, 8, 73, 74, 1, 31, 77], ⟨267, true, (45293/250000)⟩⟩, ⟨.polynomial 0, [8, 84, 78], ⟨29, true, (191333/500000)⟩⟩, ⟨.polynomial 56, [87, 85, 20], ⟨59, true, (77011/250000)⟩⟩]
def state10 : List Endpoint := [⟨59, true, (77011/250000)⟩, ⟨29, true, (191333/500000)⟩, ⟨267, true, (45293/250000)⟩, ⟨126, true, (349069/1000000)⟩, ⟨237, true, (183471/1000000)⟩, ⟨469, true, (244853/1000000)⟩, ⟨467, true, (201693/1000000)⟩, ⟨347, true, (403233/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨59, true, (77011/250000)⟩, ⟨29, true, (191333/500000)⟩, ⟨267, true, (45293/250000)⟩, ⟨126, true, (349069/1000000)⟩, ⟨469, true, (244853/1000000)⟩, ⟨467, true, (201693/1000000)⟩, ⟨679, true, (29721/200000)⟩, ⟨67, true, (217451/1000000)⟩, ⟨689, true, (5093/25000)⟩, ⟨456, true, (69917/500000)⟩, ⟨269, false, (306279/1000000)⟩, ⟨268, true, (104691/1000000)⟩, ⟨67, false, (32047/125000)⟩, ⟨56, false, (456703/1000000)⟩, ⟨236, true, (23943/200000)⟩, ⟨78, false, (55297/125000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (1589/8000)⟩, ⟨26, true, (178493/1000000)⟩, ⟨18, true, (95171/200000)⟩, ⟨27, false, (256329/1000000)⟩, ⟨149, false, (77469/250000)⟩, ⟨134, false, (412853/500000)⟩, ⟨248, false, (11257265337/25000000000)⟩, ⟨89, false, (410887/500000)⟩, ⟨58, false, (410887/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (937324727/2000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (172531/250000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 5, 6, 8, 9, 11, 14, 15, 16, 17, 18, 20, 27, 28, 29, 30, 38, 54, 55, 58, 61, 62, 64, 68, 69, 70, 71, 72, 74, 75, 76, 78, 80, 81, 82, 83, 86, 87, 88] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [7, 39, 6], ⟨69, true, (28691/62500)⟩⟩, ⟨.polynomial 58, [8, 41, 27], ⟨78, true, (403451/1000000)⟩⟩, ⟨.polynomial 59, [42, 1, 10], ⟨89, true, (11809/15625)⟩⟩, ⟨.polynomial 60, [27, 1, 42], ⟨789, false, (325323/1000000)⟩⟩, ⟨.polynomial 61, [18, 41, 38], ⟨234, true, (61143/200000)⟩⟩, ⟨.polynomial 4, [7, 16, 31], ⟨278, true, (378863/1000000)⟩⟩, ⟨.polynomial 62, [24, 42, 7, 43, 16], ⟨24, true, (389321/1000000)⟩⟩, ⟨.polynomial 63, [25, 11, 6, 44, 17], ⟨46, true, (56417/200000)⟩⟩]
def state11 : List Endpoint := [⟨46, true, (56417/200000)⟩, ⟨24, true, (389321/1000000)⟩, ⟨278, true, (378863/1000000)⟩, ⟨234, true, (61143/200000)⟩, ⟨789, false, (325323/1000000)⟩, ⟨89, true, (11809/15625)⟩, ⟨78, true, (403451/1000000)⟩, ⟨69, true, (28691/62500)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [26, 34, 48, 10, 20], ⟨268, true, (130467/1000000)⟩⟩, ⟨.polynomial 65, [1, 35, 49, 14, 21], ⟨468, true, (175489/1000000)⟩⟩, ⟨.polynomial 19, [8, 45, 49, 4, 6], ⟨27, true, (223639/1000000)⟩⟩, ⟨.polynomial 19, [9, 46, 50, 5, 31], ⟨789, true, (56767/200000)⟩⟩, ⟨.polynomial 66, [31, 0, 9, 39, 27], ⟨189, true, (464201/1000000)⟩⟩, ⟨.polynomial 67, [44, 0, 30, 43, 34], ⟨589, true, (198927/1000000)⟩⟩, ⟨.polynomial 68, [46, 13, 0, 6, 45, 54, 27], ⟨489, true, (47057/200000)⟩⟩, ⟨.polynomial 69, [38, 27, 52, 13, 5, 4, 6], ⟨47, false, (4632/15625)⟩⟩]
def state12 : List Endpoint := [⟨47, false, (4632/15625)⟩, ⟨489, true, (47057/200000)⟩, ⟨589, true, (198927/1000000)⟩, ⟨189, true, (464201/1000000)⟩, ⟨789, true, (56767/200000)⟩, ⟨27, true, (223639/1000000)⟩, ⟨468, true, (175489/1000000)⟩, ⟨268, true, (130467/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [48, 55, 1, 57, 47, 14, 0], ⟨589, true, (57389/250000)⟩⟩, ⟨.polynomial 24, [45, 10, 57, 55, 36, 54, 40], ⟨16, true, (321221/1000000)⟩⟩, ⟨.polynomial 71, [1, 10, 15, 27, 18, 8, 43], ⟨469, true, (8537/31250)⟩⟩, ⟨.polynomial 30, [54, 1, 58, 22, 20, 48, 39], ⟨169, true, (95507/250000)⟩⟩, ⟨.polynomial 36, [42, 30, 58, 53, 36, 1, 0], ⟨234, false, (36809/125000)⟩⟩]
def state13 : List Endpoint := [⟨234, false, (36809/125000)⟩, ⟨169, true, (95507/250000)⟩, ⟨469, true, (8537/31250)⟩, ⟨16, true, (321221/1000000)⟩, ⟨589, true, (57389/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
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
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  exact false_of_endpoints (index := areaIndex (2,3,4))
    (l := 16) (u := 0) (low := (61143/200000)) (high := (36809/125000))
    hstate13 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRppmpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmm
