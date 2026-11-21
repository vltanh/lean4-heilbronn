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

/-! The scalar contradiction of the CR/SH route Rppmpmppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmppmmm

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) false] ++ base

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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (75511346663/125000000000)⟩, ⟨158, false, (73861735123/100000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨349, false, (39940824811/50000000000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨248, false, (278444510433/500000000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨245, false, (153192886233/250000000000)⟩, ⟨239, false, (89833/125000)⟩, ⟨238, false, (46187547117/125000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨45, false, (4726558149/8000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨34, false, (159723757189/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨25, false, (78692068003/125000000000)⟩, ⟨24, false, (315812216187/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (27537104607/200000000000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨249, true, (356102116359/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (115969/200000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (9831876339/40000000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,1,9) false (14735214047/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((14735214047/31250000000))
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
    cap_seed hs (2,4,8) false (278444510433/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((278444510433/500000000000))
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
    cap_seed hs (2,4,5) true (153192886233/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((153192886233/250000000000))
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
    cap_seed hs (0,2,3) true (5107634881/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5107634881/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (356102116359/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-356102116359/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (72452558289/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-72452558289/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (40276242811/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-40276242811/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (115969/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-115969/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(-1,[26, 369]), (1,[36, 269]), (-1,[69, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(-1,[27, 178]), (-1,[17, 278]), (1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 2 3 6 8 9
def clause : Clause := [[(-1,[368, 29]), (-1,[689, 23]), (1,[389, 26]), (-1,[369, 28])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 2 1 7 8 9
def clause : Clause := [[(-1,[178, 29]), (-1,[789, 12]), (1,[189, 27]), (-1,[179, 28])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 8 0 3 4 1
def clause : Clause := [[(1,[34, 128]), (-1,[134, 28]), (-1,[14, 238]), (-1,[13, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (-1,[178, 249]), (1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 9 0 2 6 8
def clause : Clause := [[(-1,[26, 489]), (-1,[268, 49]), (-1,[68, 249]), (1,[28, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 8 0 2 7 9
def clause : Clause := [[(-1,[27, 589]), (-1,[279, 58]), (-1,[79, 258]), (1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 0 2 4 8
def clause : Clause := [[(-1,[24, 178]), (-1,[248, 17]), (1,[48, 127]), (-1,[28, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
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
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(1,[27, 379]), (-1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨8,0,2,4,6⟩
def clause : Clause := [[(1,[28, 468]), (-1,[48, 268]), (-1,[68, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(1,[134, 269]), (-1,[149, 236]), (-1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 7 0 5 8 9
def clause : Clause := [[(-1,[58, 279]), (-1,[589, 27]), (1,[89, 257]), (-1,[59, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(1,[36]), (1,[69]), (-1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,3,1,7)
def clause : Clause := [[(-1,[123]), (1,[127]), (1,[237]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(1,[236]), (1,[269]), (-1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(1,[127]), (1,[278]), (-1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.supportPent (2,3,6,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨0,2,4,8,9⟩
def clause : Clause := [[(1,[24, 89]), (-1,[28, 49]), (-1,[29, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (1,[126, 468]), (-1,[268, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,0,2,1,6⟩
def clause : Clause := [[(1,[28, 168]), (-1,[18, 268]), (-1,[68, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨9,0,2,6,7⟩
def clause : Clause := [[(1,[29, 679]), (-1,[69, 279]), (-1,[79, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(1,[136, 289]), (-1,[169, 238]), (-1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(-1,[128, 369]), (-1,[189, 236]), (1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 1 6 0 2 7 9
def clause : Clause := [[(1,[27, 169]), (-1,[279, 16]), (-1,[79, 126]), (-1,[29, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (2,1,8,9)
def clause : Clause := [[(-1,[128]), (1,[289]), (1,[129]), (-1,[189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.supportPent (1,9,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨9,0,2,3,4⟩
def clause : Clause := [[(-1,[29, 349]), (1,[39, 249]), (-1,[49, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 7 2 4 8 9
def clause : Clause := [[(-1,[248, 79]), (-1,[489, 27]), (-1,[289, 47]), (1,[249, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 7 2 5 8 9
def clause : Clause := [[(-1,[258, 79]), (-1,[589, 27]), (-1,[289, 57]), (1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 4 7 0 2 8 9
def clause : Clause := [[(-1,[28, 479]), (-1,[289, 47]), (1,[89, 247]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨9,0,2,5,7⟩
def clause : Clause := [[(1,[29, 579]), (-1,[59, 279]), (-1,[79, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨9,0,3,5,8⟩
def clause : Clause := [[(-1,[39, 589]), (-1,[59, 389]), (1,[89, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(1,[27, 479]), (-1,[47, 279]), (-1,[79, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 0 9 3 1 7 8
def clause : Clause := [[(1,[137, 89]), (-1,[178, 39]), (-1,[378, 19]), (-1,[138, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (-1,[17, 378]), (1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(1,[27, 179]), (-1,[17, 279]), (-1,[79, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C55.terms (by simpa [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,6,7,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 64, 52], ⟨26, false, (58993/200000)⟩⟩, ⟨.polynomial 1, [23, 63, 51], ⟨27, false, (67657/250000)⟩⟩, ⟨.polynomial 2, [22, 66, 44], ⟨36, false, (319629/1000000)⟩⟩, ⟨.polynomial 3, [12, 53, 30], ⟨127, false, (285527/1000000)⟩⟩, ⟨.polynomial 4, [87, 74, 85, 80, 28], ⟨13, true, (203/1600)⟩⟩, ⟨.polynomial 5, [88, 72, 82, 81, 29], ⟨39, true, (298193/1000000)⟩⟩, ⟨.polynomial 6, [87, 74, 84, 76, 30], ⟨18, true, (44291/250000)⟩⟩, ⟨.polynomial 7, [90, 61, 84, 68, 32], ⟨239, true, (175671/1000000)⟩⟩]
def state0 : List Endpoint := [⟨239, true, (175671/1000000)⟩, ⟨18, true, (44291/250000)⟩, ⟨39, true, (298193/1000000)⟩, ⟨13, true, (203/1600)⟩, ⟨127, false, (285527/1000000)⟩, ⟨36, false, (319629/1000000)⟩, ⟨27, false, (67657/250000)⟩, ⟨26, false, (58993/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [89, 63, 86, 65, 33], ⟨128, true, (290393/1000000)⟩⟩, ⟨.polynomial 9, [87, 63, 86, 64, 34], ⟨289, true, (35067/125000)⟩⟩, ⟨.polynomial 10, [93, 59, 86, 71, 31], ⟨235, true, (27413/125000)⟩⟩, ⟨.polynomial 11, [94, 59, 6, 72, 32], ⟨123, true, (125141/1000000)⟩⟩, ⟨.polynomial 12, [60, 53, 59, 55, 18], ⟨136, true, (56639/500000)⟩⟩, ⟨.polynomial 13, [68, 49, 67, 50, 26], ⟨489, true, (96389/1000000)⟩⟩, ⟨.polynomial 14, [82, 50, 81, 51, 33], ⟨589, true, (5047/50000)⟩⟩, ⟨.polynomial 15, [72, 43, 6, 50, 17], ⟨127, true, (30633/250000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (30633/250000)⟩, ⟨589, true, (5047/50000)⟩, ⟨489, true, (96389/1000000)⟩, ⟨136, true, (56639/500000)⟩, ⟨123, true, (125141/1000000)⟩, ⟨235, true, (27413/125000)⟩, ⟨289, true, (35067/125000)⟩, ⟨128, true, (290393/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 44, 60, 51, 18], ⟨137, true, (69737/500000)⟩⟩, ⟨.polynomial 17, [97, 58, 80, 77, 14], ⟨269, true, (108237/1000000)⟩⟩, ⟨.polynomial 18, [82, 0, 81, 70, 17], ⟨689, true, (30523/250000)⟩⟩, ⟨.polynomial 19, [98, 47, 85, 70, 15], ⟨78, true, (24233/200000)⟩⟩, ⟨.polynomial 20, [0, 70, 82, 71, 18], ⟨789, true, (68757/500000)⟩⟩, ⟨.polynomial 21, [89, 73, 85, 74, 44], ⟨568, true, (24799/200000)⟩⟩, ⟨.polynomial 22, [93, 72, 84, 76, 44], ⟨479, true, (129349/1000000)⟩⟩, ⟨.polynomial 23, [65, 100, 4, 106, 64, 101, 26], ⟨26, true, (97679/1000000)⟩⟩]
def state2 : List Endpoint := [⟨26, true, (97679/1000000)⟩, ⟨479, true, (129349/1000000)⟩, ⟨568, true, (24799/200000)⟩, ⟨789, true, (68757/500000)⟩, ⟨78, true, (24233/200000)⟩, ⟨689, true, (30523/250000)⟩, ⟨269, true, (108237/1000000)⟩, ⟨137, true, (69737/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [52, 101, 3, 105, 51, 102, 24], ⟨27, true, (53537/500000)⟩⟩, ⟨.polynomial 25, [83, 99, 62, 108, 80, 101, 46], ⟨258, true, (284483/1000000)⟩⟩, ⟨.polynomial 26, [75, 2, 99, 86, 102, 82, 47], ⟨256, true, (108549/1000000)⟩⟩, ⟨.polynomial 27, [75, 105, 99, 86, 22, 82, 48], ⟨128, true, (63853/200000)⟩⟩, ⟨.polynomial 28, [63, 18, 56, 82, 62, 78, 37], ⟨478, true, (11287/62500)⟩⟩, ⟨.polynomial 29, [102, 12, 67, 24, 98, 77, 34], ⟨47, true, (3811/31250)⟩⟩, ⟨.polynomial 30, [103, 73, 66, 25, 97, 78, 35], ⟨49, true, (305511/1000000)⟩⟩, ⟨.polynomial 31, [83, 25, 95, 23, 109, 72, 34], ⟨26, true, (108131/1000000)⟩⟩]
def state3 : List Endpoint := [⟨26, true, (108131/1000000)⟩, ⟨49, true, (305511/1000000)⟩, ⟨47, true, (3811/31250)⟩, ⟨478, true, (11287/62500)⟩, ⟨128, true, (63853/200000)⟩, ⟨256, true, (108549/1000000)⟩, ⟨258, true, (284483/1000000)⟩, ⟨27, true, (53537/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [0, 18, 84, 1, 96, 86, 55], ⟨469, true, (187/1250)⟩⟩, ⟨.polynomial 33, [8, 18, 83, 101, 95, 7, 55], ⟨578, true, (15539/100000)⟩⟩, ⟨.polynomial 34, [116, 62, 89, 100, 112, 69, 30], ⟨48, true, (261807/1000000)⟩⟩, ⟨.polynomial 35, [85, 28, 97, 7, 112, 63, 35], ⟨27, true, (119377/1000000)⟩⟩, ⟨.polynomial 36, [93, 100, 108, 88, 117, 69, 61], ⟨168, true, (137877/1000000)⟩⟩, ⟨.polynomial 37, [91, 101, 6, 89, 114, 70, 62], ⟨689, true, (27699/200000)⟩⟩, ⟨.polynomial 38, [99, 67, 95, 79, 26, 5, 45], ⟨269, true, (43213/250000)⟩⟩, ⟨.polynomial 39, [115, 67, 109, 79, 34, 5, 44], ⟨78, true, (176901/1000000)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (176901/1000000)⟩, ⟨269, true, (43213/250000)⟩, ⟨689, true, (27699/200000)⟩, ⟨168, true, (137877/1000000)⟩, ⟨27, true, (119377/1000000)⟩, ⟨48, true, (261807/1000000)⟩, ⟨578, true, (15539/100000)⟩, ⟨469, true, (187/1250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨78, true, (176901/1000000)⟩, ⟨269, true, (43213/250000)⟩, ⟨689, true, (27699/200000)⟩, ⟨168, true, (137877/1000000)⟩, ⟨27, true, (119377/1000000)⟩, ⟨48, true, (261807/1000000)⟩, ⟨469, true, (187/1250)⟩, ⟨26, true, (108131/1000000)⟩, ⟨47, true, (3811/31250)⟩, ⟨478, true, (11287/62500)⟩, ⟨256, true, (108549/1000000)⟩, ⟨479, true, (129349/1000000)⟩, ⟨568, true, (24799/200000)⟩, ⟨789, true, (68757/500000)⟩, ⟨137, true, (69737/500000)⟩, ⟨127, true, (30633/250000)⟩, ⟨589, true, (5047/50000)⟩, ⟨136, true, (56639/500000)⟩, ⟨235, true, (27413/125000)⟩, ⟨27, false, (67657/250000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨158, false, (73861735123/100000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨139, false, (641746957203/1000000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨349, false, (39940824811/50000000000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨248, false, (278444510433/500000000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨239, false, (89833/125000)⟩, ⟨238, false, (46187547117/125000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨59, false, (36160387657/62500000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨25, false, (78692068003/125000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27537104607/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (356102116359/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 17, 18, 19, 23, 24, 25, 27, 29, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 62, 63, 64, 66, 67, 68, 70, 71, 72, 75, 76, 77, 79, 81, 82, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 121, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [83, 46, 18, 70, 81, 60, 42], ⟨379, true, (26359/200000)⟩⟩, ⟨.polynomial 41, [8, 72, 62], ⟨28, true, (294131/1000000)⟩⟩, ⟨.polynomial 42, [6, 72, 62], ⟨29, true, (305377/1000000)⟩⟩, ⟨.polynomial 43, [11, 76, 52], ⟨14, true, (19247/62500)⟩⟩, ⟨.polynomial 44, [12, 74, 15], ⟨49, true, (344301/1000000)⟩⟩, ⟨.polynomial 45, [5, 75, 18], ⟨89, true, (81483/200000)⟩⟩, ⟨.polynomial 46, [16, 67, 18], ⟨258, true, (40693/125000)⟩⟩, ⟨.polynomial 47, [22, 67, 51], ⟨129, true, (77133/250000)⟩⟩]
def state5 : List Endpoint := [⟨129, true, (77133/250000)⟩, ⟨258, true, (40693/125000)⟩, ⟨89, true, (81483/200000)⟩, ⟨49, true, (344301/1000000)⟩, ⟨14, true, (19247/62500)⟩, ⟨29, true, (305377/1000000)⟩, ⟨28, true, (294131/1000000)⟩, ⟨379, true, (26359/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [69, 9, 10], ⟨289, true, (404347/1000000)⟩⟩, ⟨.polynomial 49, [37, 23, 58], ⟨347, false, (629841/1000000)⟩⟩, ⟨.polynomial 50, [67, 63, 16], ⟨349, true, (839/2500)⟩⟩, ⟨.polynomial 51, [28, 65, 14], ⟨138, true, (68831/200000)⟩⟩, ⟨.polynomial 52, [61, 21, 57], ⟨148, true, (5728/15625)⟩⟩, ⟨.polynomial 53, [0, 34], ⟨489, true, (37529/250000)⟩⟩, ⟨.polynomial 54, [83], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 55, [92], ⟨13, true, (279/1000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (37529/250000)⟩, ⟨148, true, (5728/15625)⟩, ⟨138, true, (68831/200000)⟩, ⟨349, true, (839/2500)⟩, ⟨347, false, (629841/1000000)⟩, ⟨289, true, (404347/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [74], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [58, 78, 88, 24, 100, 56], ⟨36, false, (73027/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [59, 79, 89, 25, 58, 54], ⟨69, false, (290351/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,3, true⟩, [60, 80, 90, 26, 62, 54], ⟨236, false, (144907/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [61, 81, 91, 27, 17, 49], ⟨269, false, (469817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 82, 92, 28, 99, 87, 72], ⟨456, true, (135317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [63, 83, 93, 29, 27, 85], ⟨468, true, (104571/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [64, 84, 94, 30, 18, 85, 9], ⟨469, true, (227493/1000000)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (227493/1000000)⟩, ⟨468, true, (104571/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨269, false, (469817/1000000)⟩, ⟨236, false, (144907/500000)⟩, ⟨69, false, (290351/500000)⟩, ⟨36, false, (73027/250000)⟩, ⟨145, false, (153/500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [65, 85, 95, 31, 99, 17], ⟨568, true, (26599/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [66, 86, 96, 32, 19, 16], ⟨689, true, (156963/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [66, 86, 96, 30, 69, 60], ⟨237, false, (61563/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,1, false⟩, [67, 87, 97, 31, 109, 57], ⟨127, false, (260517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,8, true⟩, [68, 88, 98, 32, 69, 57], ⟨278, false, (76131/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,1, false⟩, [69, 89, 99, 33, 13, 14, 54], ⟨137, false, (53339/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [70, 90, 100, 34, 108, 96, 80], ⟨457, true, (34393/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [71, 91, 101, 35, 26, 93], ⟨479, true, (142649/1000000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (142649/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨137, false, (53339/200000)⟩, ⟨278, false, (76131/125000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨237, false, (61563/125000)⟩, ⟨689, true, (156963/1000000)⟩, ⟨568, true, (26599/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [72, 92, 102, 36, 107, 25, 48], ⟨578, true, (199907/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [73, 93, 103, 37, 27, 24], ⟨789, true, (165329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [73, 88, 105, 114, 30, 92, 21], ⟨146, true, (389743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 89, 106, 115, 108, 49, 80], ⟨167, true, (101547/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [74, 85, 109, 44, 110, 86, 83], ⟨579, true, (118601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [74, 0, 107, 113, 35, 30, 28], ⟨278, true, (9903/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [75, 1, 108, 114, 109, 13, 12], ⟨678, true, (10971/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [71, 16, 100, 103, 36, 34, 33], ⟨69, true, (328917/1000000)⟩⟩]
def state9 : List Endpoint := [⟨69, true, (328917/1000000)⟩, ⟨678, true, (10971/100000)⟩, ⟨278, true, (9903/31250)⟩, ⟨579, true, (118601/1000000)⟩, ⟨167, true, (101547/1000000)⟩, ⟨146, true, (389743/1000000)⟩, ⟨789, true, (165329/1000000)⟩, ⟨578, true, (199907/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [72, 17, 101, 104, 100, 8, 6], ⟨679, true, (11337/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [71, 85, 101, 56, 110, 99, 30], ⟨347, true, (375559/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [72, 86, 102, 57, 110, 59, 95], ⟨367, true, (96999/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [73, 87, 103, 58, 107, 8, 19], ⟨467, true, (46619/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [74, 88, 104, 59, 107, 31, 30], ⟨478, true, (218231/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [73, 94, 59, 3, 114, 30], ⟨237, true, (166637/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [36, 2, 3, 103, 30, 42, 119], ⟨16, true, (45293/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [37, 3, 4, 104, 105, 61], ⟨136, true, (63737/500000)⟩⟩]
def state10 : List Endpoint := [⟨136, true, (63737/500000)⟩, ⟨16, true, (45293/250000)⟩, ⟨237, true, (166637/1000000)⟩, ⟨478, true, (218231/1000000)⟩, ⟨467, true, (46619/250000)⟩, ⟨367, true, (96999/1000000)⟩, ⟨347, true, (375559/1000000)⟩, ⟨679, true, (11337/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨136, true, (63737/500000)⟩, ⟨16, true, (45293/250000)⟩, ⟨237, true, (166637/1000000)⟩, ⟨478, true, (218231/1000000)⟩, ⟨467, true, (46619/250000)⟩, ⟨367, true, (96999/1000000)⟩, ⟨679, true, (11337/100000)⟩, ⟨69, true, (328917/1000000)⟩, ⟨678, true, (10971/100000)⟩, ⟨278, true, (9903/31250)⟩, ⟨579, true, (118601/1000000)⟩, ⟨167, true, (101547/1000000)⟩, ⟨146, true, (389743/1000000)⟩, ⟨789, true, (165329/1000000)⟩, ⟨578, true, (199907/1000000)⟩, ⟨479, true, (142649/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨137, false, (53339/200000)⟩, ⟨278, false, (76131/125000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨237, false, (61563/125000)⟩, ⟨689, true, (156963/1000000)⟩, ⟨568, true, (26599/200000)⟩, ⟨469, true, (227493/1000000)⟩, ⟨468, true, (104571/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨269, false, (469817/1000000)⟩, ⟨236, false, (144907/500000)⟩, ⟨69, false, (290351/500000)⟩, ⟨36, false, (73027/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, true, (68831/200000)⟩, ⟨129, true, (77133/250000)⟩, ⟨14, true, (19247/62500)⟩, ⟨29, true, (305377/1000000)⟩, ⟨28, true, (294131/1000000)⟩, ⟨379, true, (26359/200000)⟩, ⟨269, true, (43213/250000)⟩, ⟨168, true, (137877/1000000)⟩, ⟨48, true, (261807/1000000)⟩, ⟨47, true, (3811/31250)⟩, ⟨256, true, (108549/1000000)⟩, ⟨27, false, (67657/250000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨158, false, (73861735123/100000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨349, false, (39940824811/50000000000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨128, false, (821544626781/1000000000000)⟩, ⟨248, false, (278444510433/500000000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27537104607/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (356102116359/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 40, 44, 45, 46, 47, 49, 51, 53, 56, 58, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 84, 86, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [51, 23, 72, 76, 32, 83, 34], ⟨126, true, (315667/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [50, 22, 73, 74, 100, 38, 37], ⟨26, true, (15239/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [51, 23, 74, 75, 4, 11, 81], ⟨267, true, (143007/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [51, 68, 6, 71, 90, 35, 88], ⟨237, true, (91113/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [52, 69, 7, 72, 56, 79], ⟨347, false, (601767/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [53, 70, 8, 73, 82, 38], ⟨137, true, (74407/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [53, 71, 20, 73, 103, 37, 102], ⟨37, true, (316879/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [53, 20, 71, 72, 105, 44, 43], ⟨27, true, (156659/1000000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (156659/1000000)⟩, ⟨37, true, (316879/1000000)⟩, ⟨137, true, (74407/500000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨237, true, (91113/500000)⟩, ⟨267, true, (143007/1000000)⟩, ⟨26, true, (15239/100000)⟩, ⟨126, true, (315667/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [54, 21, 72, 73, 9, 97, 15], ⟨67, true, (3069/20000)⟩⟩, ⟨.polynomial 0, [7, 98, 89], ⟨28, true, (33839/100000)⟩⟩, ⟨.polynomial 1, [2, 98, 89], ⟨29, true, (342659/1000000)⟩⟩, ⟨.polynomial 57, [4, 99, 49], ⟨39, true, (270837/500000)⟩⟩, ⟨.polynomial 58, [54, 100, 27], ⟨49, true, (357601/1000000)⟩⟩, ⟨.polynomial 59, [106, 101, 23], ⟨59, true, (304601/1000000)⟩⟩, ⟨.polynomial 60, [5, 102, 20], ⟨69, true, (17991/50000)⟩⟩, ⟨.polynomial 61, [97, 95, 39], ⟨248, true, (290571/1000000)⟩⟩]
def state12 : List Endpoint := [⟨248, true, (290571/1000000)⟩, ⟨69, true, (17991/50000)⟩, ⟨59, true, (304601/1000000)⟩, ⟨49, true, (357601/1000000)⟩, ⟨39, true, (270837/500000)⟩, ⟨29, true, (342659/1000000)⟩, ⟨28, true, (33839/100000)⟩, ⟨67, true, (3069/20000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [59, 96, 38], ⟨258, true, (20909/62500)⟩⟩, ⟨.polynomial 63, [16, 97, 57], ⟨128, true, (34159/62500)⟩⟩, ⟨.polynomial 64, [15, 98, 26], ⟨278, true, (345717/1000000)⟩⟩, ⟨.polynomial 65, [95, 24, 23], ⟨347, true, (15059/40000)⟩⟩, ⟨.polynomial 66, [96, 92, 43], ⟨349, true, (413493/1000000)⟩⟩, ⟨.polynomial 67, [21, 94, 61], ⟨138, true, (358351/1000000)⟩⟩, ⟨.polynomial 68, [16, 60, 86], ⟨139, true, (373609/1000000)⟩⟩, ⟨.polynomial 69, [28, 96, 31], ⟨378, true, (299709/1000000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (299709/1000000)⟩, ⟨139, true, (373609/1000000)⟩, ⟨138, true, (358351/1000000)⟩, ⟨349, true, (413493/1000000)⟩, ⟨347, true, (15059/40000)⟩, ⟨278, true, (345717/1000000)⟩, ⟨128, true, (34159/62500)⟩, ⟨258, true, (20909/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [92, 27, 89], ⟨148, true, (404231/1000000)⟩⟩, ⟨.polynomial 71, [92, 39, 90], ⟨158, true, (385907/1000000)⟩⟩, ⟨.polynomial 72, [37, 90, 32], ⟨169, true, (307917/1000000)⟩⟩, ⟨.polynomial 8, [125, 11, 17, 110, 82], ⟨24, true, (265373/1000000)⟩⟩, ⟨.polynomial 73, [115, 102, 60, 106, 80], ⟨235, true, (234099/1000000)⟩⟩, ⟨.polynomial 74, [116, 6, 61, 8, 81], ⟨239, true, (50933/200000)⟩⟩, ⟨.polynomial 75, [107, 35, 106, 24, 25], ⟨136, true, (8429/62500)⟩⟩, ⟨.polynomial 76, [101, 97, 100, 5, 61], ⟨589, true, (2911/20000)⟩⟩]
def state14 : List Endpoint := [⟨589, true, (2911/20000)⟩, ⟨136, true, (8429/62500)⟩, ⟨239, true, (50933/200000)⟩, ⟨235, true, (234099/1000000)⟩, ⟨24, true, (265373/1000000)⟩, ⟨169, true, (307917/1000000)⟩, ⟨158, true, (385907/1000000)⟩, ⟨148, true, (404231/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨589, true, (2911/20000)⟩, ⟨136, true, (8429/62500)⟩, ⟨239, true, (50933/200000)⟩, ⟨235, true, (234099/1000000)⟩, ⟨24, true, (265373/1000000)⟩, ⟨169, true, (307917/1000000)⟩, ⟨148, true, (404231/1000000)⟩, ⟨378, true, (299709/1000000)⟩, ⟨139, true, (373609/1000000)⟩, ⟨138, true, (358351/1000000)⟩, ⟨349, true, (413493/1000000)⟩, ⟨347, true, (15059/40000)⟩, ⟨278, true, (345717/1000000)⟩, ⟨128, true, (34159/62500)⟩, ⟨258, true, (20909/62500)⟩, ⟨248, true, (290571/1000000)⟩, ⟨69, true, (17991/50000)⟩, ⟨59, true, (304601/1000000)⟩, ⟨49, true, (357601/1000000)⟩, ⟨39, true, (270837/500000)⟩, ⟨29, true, (342659/1000000)⟩, ⟨28, true, (33839/100000)⟩, ⟨27, true, (156659/1000000)⟩, ⟨37, true, (316879/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨237, true, (91113/500000)⟩, ⟨126, true, (315667/1000000)⟩, ⟨16, true, (45293/250000)⟩, ⟨367, true, (96999/1000000)⟩, ⟨167, true, (101547/1000000)⟩, ⟨146, true, (389743/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨137, false, (53339/200000)⟩, ⟨278, false, (76131/125000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨237, false, (61563/125000)⟩, ⟨469, true, (227493/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨269, false, (469817/1000000)⟩, ⟨236, false, (144907/500000)⟩, ⟨69, false, (290351/500000)⟩, ⟨36, false, (73027/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨14, true, (19247/62500)⟩, ⟨269, true, (43213/250000)⟩, ⟨48, true, (261807/1000000)⟩, ⟨27, false, (67657/250000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨248, false, (278444510433/500000000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27537104607/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (356102116359/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (72452558289/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 31, 33, 37, 43, 44, 48, 49, 50, 51, 52, 55, 57, 58, 59, 60, 61, 62, 63, 64, 67, 71, 73, 76, 77, 78, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [43, 6, 45, 9, 54], ⟨18, true, (258763/1000000)⟩⟩, ⟨.polynomial 15, [85, 67, 14, 70, 52], ⟨127, true, (637/4000)⟩⟩, ⟨.polynomial 78, [80, 69, 10, 74, 55], ⟨149, true, (27089/200000)⟩⟩, ⟨.polynomial 16, [81, 69, 12, 72, 54], ⟨137, true, (150849/1000000)⟩⟩, ⟨.polynomial 79, [31, 85, 94, 30, 53], ⟨168, true, (156649/1000000)⟩⟩, ⟨.polynomial 18, [95, 51, 21, 86, 54], ⟨689, true, (167947/1000000)⟩⟩, ⟨.polynomial 80, [29, 86, 95, 31, 54], ⟨379, true, (34303/200000)⟩⟩, ⟨.polynomial 19, [29, 73, 99, 19, 41], ⟨78, true, (179339/1000000)⟩⟩]
def state15 : List Endpoint := [⟨78, true, (179339/1000000)⟩, ⟨379, true, (34303/200000)⟩, ⟨689, true, (167947/1000000)⟩, ⟨168, true, (156649/1000000)⟩, ⟨137, true, (150849/1000000)⟩, ⟨149, true, (27089/200000)⟩, ⟨127, true, (637/4000)⟩, ⟨18, true, (258763/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [0, 88, 97, 20, 56], ⟨789, true, (11277/62500)⟩⟩, ⟨.polynomial 81, [20, 75, 16, 78, 41], ⟨478, true, (117897/500000)⟩⟩, ⟨.polynomial 82, [57, 91, 100, 25, 73], ⟨468, true, (13351/125000)⟩⟩, ⟨.polynomial 21, [104, 92, 101, 25, 74], ⟨568, true, (26947/200000)⟩⟩, ⟨.polynomial 22, [30, 92, 101, 94, 74], ⟨479, true, (145357/1000000)⟩⟩, ⟨.polynomial 83, [19, 110, 22, 109, 89, 108, 67], ⟨58, true, (192797/500000)⟩⟩, ⟨.polynomial 84, [11, 101, 22, 97, 24, 40, 68], ⟨269, true, (51567/250000)⟩⟩, ⟨.polynomial 85, [1, 95, 15, 37, 32, 27, 74], ⟨257, true, (25527/125000)⟩⟩]
def state16 : List Endpoint := [⟨257, true, (25527/125000)⟩, ⟨269, true, (51567/250000)⟩, ⟨58, true, (192797/500000)⟩, ⟨479, true, (145357/1000000)⟩, ⟨568, true, (26947/200000)⟩, ⟨468, true, (13351/125000)⟩, ⟨478, true, (117897/500000)⟩, ⟨789, true, (11277/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [89, 37, 32, 102, 35, 97, 71], ⟨36, true, (133713/1000000)⟩⟩, ⟨.polynomial 87, [47, 97, 46, 99, 86, 2, 73], ⟨467, true, (194241/1000000)⟩⟩, ⟨.polynomial 29, [114, 14, 49, 61, 112, 96, 71], ⟨47, true, (19459/125000)⟩⟩, ⟨.polynomial 88, [104, 20, 56, 63, 102, 94, 73], ⟨256, true, (138139/1000000)⟩⟩, ⟨.polynomial 31, [101, 39, 110, 22, 41, 93, 72], ⟨26, true, (5093/31250)⟩⟩, ⟨.polynomial 89, [27, 5, 34, 52, 36, 89, 79], ⟨578, true, (212703/1000000)⟩⟩, ⟨.polynomial 34, [26, 88, 37, 114, 43, 91, 56], ⟨48, true, (319261/1000000)⟩⟩, ⟨.polynomial 35, [103, 22, 112, 36, 43, 89, 73], ⟨27, true, (176729/1000000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (176729/1000000)⟩, ⟨48, true, (319261/1000000)⟩, ⟨578, true, (212703/1000000)⟩, ⟨26, true, (5093/31250)⟩, ⟨256, true, (138139/1000000)⟩, ⟨47, true, (19459/125000)⟩, ⟨467, true, (194241/1000000)⟩, ⟨36, true, (133713/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 35, [104, 23, 113, 37, 44, 90, 72], ⟨189, true, (98623/250000)⟩⟩, ⟨.polynomial 38, [113, 30, 109, 98, 69, 61, 79], ⟨269, true, (117051/500000)⟩⟩, ⟨.polynomial 39, [123, 92, 121, 33, 69, 4, 79], ⟨78, true, (28741/125000)⟩⟩, ⟨.polynomial 41, [6, 117, 108], ⟨28, true, (21811/62500)⟩⟩, ⟨.polynomial 42, [4, 117, 108], ⟨29, true, (362729/1000000)⟩⟩, ⟨.polynomial 90, [12, 119, 103], ⟨38, true, (319713/1000000)⟩⟩, ⟨.polynomial 91, [71, 70, 103], ⟨39, false, (77981/100000)⟩⟩, ⟨.polynomial 92, [54, 120, 24], ⟨39, true, (290697/500000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (290697/500000)⟩, ⟨39, false, (77981/100000)⟩, ⟨38, true, (319713/1000000)⟩, ⟨29, true, (362729/1000000)⟩, ⟨28, true, (21811/62500)⟩, ⟨78, true, (28741/125000)⟩, ⟨269, true, (117051/500000)⟩, ⟨189, true, (98623/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨39, true, (290697/500000)⟩, ⟨39, false, (77981/100000)⟩, ⟨38, true, (319713/1000000)⟩, ⟨29, true, (362729/1000000)⟩, ⟨28, true, (21811/62500)⟩, ⟨78, true, (28741/125000)⟩, ⟨269, true, (117051/500000)⟩, ⟨189, true, (98623/250000)⟩, ⟨27, true, (176729/1000000)⟩, ⟨48, true, (319261/1000000)⟩, ⟨26, true, (5093/31250)⟩, ⟨256, true, (138139/1000000)⟩, ⟨47, true, (19459/125000)⟩, ⟨467, true, (194241/1000000)⟩, ⟨36, true, (133713/1000000)⟩, ⟨58, true, (192797/500000)⟩, ⟨479, true, (145357/1000000)⟩, ⟨568, true, (26947/200000)⟩, ⟨468, true, (13351/125000)⟩, ⟨478, true, (117897/500000)⟩, ⟨789, true, (11277/62500)⟩, ⟨379, true, (34303/200000)⟩, ⟨689, true, (167947/1000000)⟩, ⟨168, true, (156649/1000000)⟩, ⟨137, true, (150849/1000000)⟩, ⟨127, true, (637/4000)⟩, ⟨18, true, (258763/1000000)⟩, ⟨589, true, (2911/20000)⟩, ⟨136, true, (8429/62500)⟩, ⟨235, true, (234099/1000000)⟩, ⟨349, true, (413493/1000000)⟩, ⟨59, true, (304601/1000000)⟩, ⟨37, true, (316879/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨126, true, (315667/1000000)⟩, ⟨367, true, (96999/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨278, false, (76131/125000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨237, false, (61563/125000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨269, false, (469817/1000000)⟩, ⟨236, false, (144907/500000)⟩, ⟨36, false, (73027/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨248, false, (278444510433/500000000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (356102116359/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 35, 42, 49, 55, 56, 58, 60, 63, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [12, 90, 68], ⟨14, true, (42709/125000)⟩⟩, ⟨.polynomial 44, [13, 88, 17], ⟨49, true, (394029/1000000)⟩⟩, ⟨.polynomial 45, [7, 89, 22], ⟨89, true, (1573/3125)⟩⟩, ⟨.polynomial 93, [42, 41, 27], ⟨123, false, (150543/250000)⟩⟩, ⟨.polynomial 94, [46, 45, 75], ⟨239, false, (666631/1000000)⟩⟩, ⟨.polynomial 95, [86, 84, 23], ⟨248, true, (36601/125000)⟩⟩, ⟨.polynomial 46, [17, 85, 23], ⟨258, true, (182937/500000)⟩⟩, ⟨.polynomial 96, [41, 86, 30], ⟨128, true, (141329/250000)⟩⟩]
def state19 : List Endpoint := [⟨128, true, (141329/250000)⟩, ⟨258, true, (182937/500000)⟩, ⟨248, true, (36601/125000)⟩, ⟨239, false, (666631/1000000)⟩, ⟨123, false, (150543/250000)⟩, ⟨89, true, (1573/3125)⟩, ⟨49, true, (394029/1000000)⟩, ⟨14, true, (42709/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 97, [46, 0, 73], ⟨278, true, (397799/1000000)⟩⟩, ⟨.polynomial 97, [47, 46, 74], ⟨128, false, (155313/200000)⟩⟩, ⟨.polynomial 47, [35, 88, 74], ⟨129, true, (1381/4000)⟩⟩, ⟨.polynomial 48, [90, 17, 33], ⟨289, true, (495049/1000000)⟩⟩, ⟨.polynomial 98, [87, 47, 25], ⟨347, true, (4803/12500)⟩⟩, ⟨.polynomial 51, [41, 85, 36], ⟨138, true, (384513/1000000)⟩⟩, ⟨.polynomial 52, [82, 33, 79], ⟨148, true, (210897/500000)⟩⟩, ⟨.polynomial 99, [61, 53], ⟨237, true, (207949/1000000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (207949/1000000)⟩, ⟨148, true, (210897/500000)⟩, ⟨138, true, (384513/1000000)⟩, ⟨347, true, (4803/12500)⟩, ⟨289, true, (495049/1000000)⟩, ⟨129, true, (1381/4000)⟩, ⟨128, false, (155313/200000)⟩, ⟨278, true, (397799/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [1, 65], ⟨489, true, (2159/12500)⟩⟩, ⟨.polynomial 54, [13], ⟨234, false, (150543/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [80, 97, 106, 28, 113, 8], ⟨126, false, (458267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [81, 98, 107, 29, 22, 73], ⟨269, false, (458727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [82, 99, 108, 30, 29, 14], ⟨468, true, (2367/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [83, 100, 109, 31, 36, 14], ⟨568, true, (29061/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [84, 101, 110, 32, 112, 47, 87], ⟨167, true, (10581/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [85, 102, 111, 33, 49, 15], ⟨168, true, (31869/200000)⟩⟩]
def state21 : List Endpoint := [⟨168, true, (31869/200000)⟩, ⟨167, true, (10581/100000)⟩, ⟨568, true, (29061/200000)⟩, ⟨468, true, (2367/20000)⟩, ⟨269, false, (458727/1000000)⟩, ⟨126, false, (458267/1000000)⟩, ⟨234, false, (150543/250000)⟩, ⟨489, true, (2159/12500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [86, 103, 112, 34, 29, 15], ⟨678, true, (60689/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [87, 104, 113, 35, 22, 13], ⟨689, true, (193053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [87, 104, 113, 34, 89, 21], ⟨237, false, (230833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [88, 105, 114, 35, 41, 112, 98], ⟨367, true, (101291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [89, 106, 115, 36, 26, 108], ⟨479, true, (152777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [90, 107, 116, 37, 44, 22, 56], ⟨578, true, (239311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [91, 108, 117, 38, 27, 18], ⟨789, true, (203343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [91, 103, 119, 45, 30, 107, 16], ⟨146, true, (427663/1000000)⟩⟩]
def state22 : List Endpoint := [⟨146, true, (427663/1000000)⟩, ⟨789, true, (203343/1000000)⟩, ⟨578, true, (239311/1000000)⟩, ⟨479, true, (152777/1000000)⟩, ⟨367, true, (101291/1000000)⟩, ⟨237, false, (230833/500000)⟩, ⟨689, true, (193053/1000000)⟩, ⟨678, true, (60689/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [92, 104, 120, 46, 44, 19, 51], ⟨467, true, (2189/10000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [93, 105, 121, 47, 31, 63, 16], ⟨469, true, (25771/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [93, 102, 124, 46, 65, 103, 100], ⟨579, true, (977/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [17, 110, 116, 120, 43, 67, 47], ⟨67, true, (183821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [18, 111, 117, 121, 39, 36, 34], ⟨69, true, (401333/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [93, 16, 116, 118, 115, 8, 6], ⟨679, true, (121409/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [93, 102, 116, 63, 32, 23, 21], ⟨478, true, (24553/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [72, 6, 11, 114, 84, 38, 129], ⟨16, true, (50629/250000)⟩⟩]
def state23 : List Endpoint := [⟨16, true, (50629/250000)⟩, ⟨478, true, (24553/100000)⟩, ⟨679, true, (121409/1000000)⟩, ⟨69, true, (401333/1000000)⟩, ⟨67, true, (183821/1000000)⟩, ⟨579, true, (977/8000)⟩, ⟨469, true, (25771/100000)⟩, ⟨467, true, (2189/10000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨16, true, (50629/250000)⟩, ⟨478, true, (24553/100000)⟩, ⟨679, true, (121409/1000000)⟩, ⟨69, true, (401333/1000000)⟩, ⟨67, true, (183821/1000000)⟩, ⟨579, true, (977/8000)⟩, ⟨469, true, (25771/100000)⟩, ⟨467, true, (2189/10000)⟩, ⟨146, true, (427663/1000000)⟩, ⟨789, true, (203343/1000000)⟩, ⟨578, true, (239311/1000000)⟩, ⟨479, true, (152777/1000000)⟩, ⟨367, true, (101291/1000000)⟩, ⟨237, false, (230833/500000)⟩, ⟨689, true, (193053/1000000)⟩, ⟨678, true, (60689/500000)⟩, ⟨168, true, (31869/200000)⟩, ⟨167, true, (10581/100000)⟩, ⟨568, true, (29061/200000)⟩, ⟨468, true, (2367/20000)⟩, ⟨269, false, (458727/1000000)⟩, ⟨126, false, (458267/1000000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨138, true, (384513/1000000)⟩, ⟨129, true, (1381/4000)⟩, ⟨128, false, (155313/200000)⟩, ⟨278, true, (397799/1000000)⟩, ⟨128, true, (141329/250000)⟩, ⟨14, true, (42709/125000)⟩, ⟨39, true, (290697/500000)⟩, ⟨39, false, (77981/100000)⟩, ⟨38, true, (319713/1000000)⟩, ⟨29, true, (362729/1000000)⟩, ⟨28, true, (21811/62500)⟩, ⟨78, true, (28741/125000)⟩, ⟨269, true, (117051/500000)⟩, ⟨189, true, (98623/250000)⟩, ⟨27, true, (176729/1000000)⟩, ⟨48, true, (319261/1000000)⟩, ⟨256, true, (138139/1000000)⟩, ⟨47, true, (19459/125000)⟩, ⟨58, true, (192797/500000)⟩, ⟨379, true, (34303/200000)⟩, ⟨137, true, (150849/1000000)⟩, ⟨235, true, (234099/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨236, false, (144907/500000)⟩, ⟨36, false, (73027/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨26, false, (58993/200000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (356102116359/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 29, 30, 31, 32, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 55, 61, 64, 69, 73, 76, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [45, 7, 12, 81, 82, 43], ⟨136, true, (4379/31250)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [59, 15, 78, 79, 103, 34, 33], ⟨26, true, (33701/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [60, 16, 79, 80, 55, 29, 26], ⟨126, true, (329637/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [60, 74, 4, 77, 91, 30], ⟨127, true, (161941/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [61, 75, 5, 78, 86, 27], ⟨137, true, (154599/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [61, 14, 75, 76, 57, 36, 34], ⟨37, true, (331821/1000000)⟩⟩, ⟨.polynomial 0, [4, 100, 91], ⟨28, true, (70901/200000)⟩⟩, ⟨.polynomial 57, [1, 100, 49], ⟨39, true, (37271/62500)⟩⟩]
def state24 : List Endpoint := [⟨39, true, (37271/62500)⟩, ⟨28, true, (70901/200000)⟩, ⟨37, true, (331821/1000000)⟩, ⟨137, true, (154599/1000000)⟩, ⟨127, true, (161941/1000000)⟩, ⟨126, true, (329637/1000000)⟩, ⟨26, true, (33701/200000)⟩, ⟨136, true, (4379/31250)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 58, [48, 101, 19], ⟨49, true, (401449/1000000)⟩⟩, ⟨.polynomial 59, [106, 102, 14], ⟨59, true, (493/1600)⟩⟩, ⟨.polynomial 61, [97, 95, 29], ⟨248, true, (6087/20000)⟩⟩, ⟨.polynomial 62, [50, 96, 29], ⟨258, true, (94111/250000)⟩⟩, ⟨.polynomial 63, [9, 97, 28], ⟨128, true, (290991/500000)⟩⟩, ⟨.polynomial 3, [9, 97, 83], ⟨129, true, (347941/1000000)⟩⟩, ⟨.polynomial 100, [99, 49, 28], ⟨289, true, (104031/200000)⟩⟩, ⟨.polynomial 65, [96, 27, 22], ⟨347, true, (413191/1000000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (413191/1000000)⟩, ⟨289, true, (104031/200000)⟩, ⟨129, true, (347941/1000000)⟩, ⟨128, true, (290991/500000)⟩, ⟨258, true, (94111/250000)⟩, ⟨248, true, (6087/20000)⟩, ⟨59, true, (493/1600)⟩, ⟨49, true, (401449/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [97, 93, 22], ⟨349, true, (44371/100000)⟩⟩, ⟨.polynomial 67, [16, 95, 33], ⟨138, true, (392473/1000000)⟩⟩, ⟨.polynomial 68, [13, 60, 88], ⟨139, true, (209557/500000)⟩⟩, ⟨.polynomial 69, [31, 97, 34], ⟨378, true, (315669/1000000)⟩⟩, ⟨.polynomial 70, [94, 21, 91], ⟨148, true, (43153/100000)⟩⟩, ⟨.polynomial 71, [94, 31, 92], ⟨158, true, (425311/1000000)⟩⟩, ⟨.polynomial 72, [39, 92, 24], ⟨169, true, (320219/1000000)⟩⟩, ⟨.polynomial 101, [16, 14, 55, 61, 87], ⟨24, true, (8037/25000)⟩⟩]
def state26 : List Endpoint := [⟨24, true, (8037/25000)⟩, ⟨169, true, (320219/1000000)⟩, ⟨158, true, (425311/1000000)⟩, ⟨148, true, (43153/100000)⟩, ⟨378, true, (315669/1000000)⟩, ⟨139, true, (209557/500000)⟩, ⟨138, true, (392473/1000000)⟩, ⟨349, true, (44371/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 74, [116, 5, 77, 7, 84], ⟨239, true, (69791/250000)⟩⟩, ⟨.polynomial 76, [101, 97, 100, 3, 76], ⟨589, true, (6301/40000)⟩⟩, ⟨.polynomial 77, [78, 5, 54, 8, 86], ⟨18, true, (36891/125000)⟩⟩, ⟨.polynomial 15, [115, 98, 14, 101, 84], ⟨127, true, (16433/100000)⟩⟩, ⟨.polynomial 16, [110, 99, 10, 102, 85], ⟨137, true, (7787/50000)⟩⟩, ⟨.polynomial 79, [29, 114, 123, 26, 84], ⟨168, true, (167783/1000000)⟩⟩, ⟨.polynomial 102, [117, 0, 115, 38, 51], ⟨468, true, (60419/500000)⟩⟩, ⟨.polynomial 80, [25, 115, 124, 53, 85], ⟨379, true, (185489/1000000)⟩⟩]
def state27 : List Endpoint := [⟨379, true, (185489/1000000)⟩, ⟨468, true, (60419/500000)⟩, ⟨168, true, (167783/1000000)⟩, ⟨137, true, (7787/50000)⟩, ⟨127, true, (16433/100000)⟩, ⟨18, true, (36891/125000)⟩, ⟨589, true, (6301/40000)⟩, ⟨239, true, (69791/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨379, true, (185489/1000000)⟩, ⟨468, true, (60419/500000)⟩, ⟨137, true, (7787/50000)⟩, ⟨127, true, (16433/100000)⟩, ⟨18, true, (36891/125000)⟩, ⟨589, true, (6301/40000)⟩, ⟨239, true, (69791/250000)⟩, ⟨24, true, (8037/25000)⟩, ⟨169, true, (320219/1000000)⟩, ⟨148, true, (43153/100000)⟩, ⟨378, true, (315669/1000000)⟩, ⟨139, true, (209557/500000)⟩, ⟨138, true, (392473/1000000)⟩, ⟨349, true, (44371/100000)⟩, ⟨347, true, (413191/1000000)⟩, ⟨289, true, (104031/200000)⟩, ⟨129, true, (347941/1000000)⟩, ⟨128, true, (290991/500000)⟩, ⟨258, true, (94111/250000)⟩, ⟨248, true, (6087/20000)⟩, ⟨59, true, (493/1600)⟩, ⟨49, true, (401449/1000000)⟩, ⟨39, true, (37271/62500)⟩, ⟨28, true, (70901/200000)⟩, ⟨37, true, (331821/1000000)⟩, ⟨126, true, (329637/1000000)⟩, ⟨16, true, (50629/250000)⟩, ⟨69, true, (401333/1000000)⟩, ⟨67, true, (183821/1000000)⟩, ⟨469, true, (25771/100000)⟩, ⟨146, true, (427663/1000000)⟩, ⟨237, false, (230833/500000)⟩, ⟨167, true, (10581/100000)⟩, ⟨269, false, (458727/1000000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨278, true, (397799/1000000)⟩, ⟨14, true, (42709/125000)⟩, ⟨39, false, (77981/100000)⟩, ⟨29, true, (362729/1000000)⟩, ⟨78, true, (28741/125000)⟩, ⟨269, true, (117051/500000)⟩, ⟨189, true, (98623/250000)⟩, ⟨27, true, (176729/1000000)⟩, ⟨58, true, (192797/500000)⟩, ⟨235, true, (234099/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨236, false, (144907/500000)⟩, ⟨36, false, (73027/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (356102116359/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 32, 35, 36, 38, 40, 45, 49, 52, 54, 57, 58, 60, 62, 64, 66, 67, 68, 69, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 20, [40, 84, 93, 36, 55], ⟨789, true, (43143/200000)⟩⟩, ⟨.polynomial 21, [45, 86, 95, 19, 69], ⟨568, true, (36837/250000)⟩⟩, ⟨.polynomial 103, [6, 87, 96, 19, 70], ⟨168, true, (169599/1000000)⟩⟩, ⟨.polynomial 22, [24, 87, 96, 89, 70], ⟨479, true, (9643/62500)⟩⟩, ⟨.polynomial 104, [31, 88, 97, 45, 71], ⟨679, true, (129417/1000000)⟩⟩, ⟨.polynomial 83, [14, 105, 17, 104, 85, 103, 65], ⟨58, true, (411919/1000000)⟩⟩, ⟨.polynomial 85, [0, 90, 11, 49, 26, 42, 70], ⟨257, true, (235043/1000000)⟩⟩, ⟨.polynomial 27, [89, 30, 44, 97, 60, 26, 42], ⟨34, true, (116769/250000)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (116769/250000)⟩, ⟨257, true, (235043/1000000)⟩, ⟨58, true, (411919/1000000)⟩, ⟨679, true, (129417/1000000)⟩, ⟨479, true, (9643/62500)⟩, ⟨168, true, (169599/1000000)⟩, ⟨568, true, (36837/250000)⟩, ⟨789, true, (43143/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 86, [85, 31, 35, 98, 30, 93, 69], ⟨36, true, (145823/1000000)⟩⟩, ⟨.polynomial 105, [17, 99, 86, 26, 20, 94, 70], ⟨136, true, (28499/200000)⟩⟩, ⟨.polynomial 28, [84, 25, 81, 96, 19, 94, 72], ⟨478, true, (16121/62500)⟩⟩, ⟨.polynomial 29, [110, 13, 58, 64, 108, 93, 70], ⟨47, true, (78411/500000)⟩⟩, ⟨.polynomial 88, [101, 2, 61, 66, 99, 91, 72], ⟨256, true, (6997/50000)⟩⟩, ⟨.polynomial 106, [30, 90, 55, 104, 29, 91, 74], ⟨136, true, (142829/1000000)⟩⟩, ⟨.polynomial 31, [99, 36, 108, 20, 37, 91, 72], ⟨26, true, (176661/1000000)⟩⟩, ⟨.polynomial 107, [116, 16, 19, 102, 38, 45, 50], ⟨46, true, (49009/200000)⟩⟩]
def state29 : List Endpoint := [⟨46, true, (49009/200000)⟩, ⟨26, true, (176661/1000000)⟩, ⟨136, true, (142829/1000000)⟩, ⟨256, true, (6997/50000)⟩, ⟨47, true, (78411/500000)⟩, ⟨478, true, (16121/62500)⟩, ⟨136, true, (28499/200000)⟩, ⟨36, true, (145823/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 89, [25, 9, 33, 63, 35, 89, 79], ⟨578, true, (241523/1000000)⟩⟩, ⟨.polynomial 108, [101, 43, 110, 42, 56, 49, 72], ⟨169, true, (324691/1000000)⟩⟩, ⟨.polynomial 34, [25, 89, 37, 114, 41, 92, 66], ⟨48, true, (174981/500000)⟩⟩, ⟨.polynomial 35, [103, 23, 112, 36, 58, 90, 75], ⟨27, true, (190873/1000000)⟩⟩, ⟨.polynomial 35, [104, 24, 113, 37, 59, 91, 75], ⟨189, true, (26629/62500)⟩⟩, ⟨.polynomial 38, [113, 3, 109, 98, 75, 50, 81], ⟨269, true, (124653/500000)⟩⟩, ⟨.polynomial 109, [14, 93, 59, 32, 75, 11, 82], ⟨78, true, (32363/125000)⟩⟩, ⟨.polynomial 41, [8, 117, 108], ⟨28, true, (362661/1000000)⟩⟩]
def state30 : List Endpoint := [⟨28, true, (362661/1000000)⟩, ⟨78, true, (32363/125000)⟩, ⟨269, true, (124653/500000)⟩, ⟨189, true, (26629/62500)⟩, ⟨27, true, (190873/1000000)⟩, ⟨48, true, (174981/500000)⟩, ⟨169, true, (324691/1000000)⟩, ⟨578, true, (241523/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨28, true, (362661/1000000)⟩, ⟨78, true, (32363/125000)⟩, ⟨269, true, (124653/500000)⟩, ⟨189, true, (26629/62500)⟩, ⟨27, true, (190873/1000000)⟩, ⟨48, true, (174981/500000)⟩, ⟨578, true, (241523/1000000)⟩, ⟨46, true, (49009/200000)⟩, ⟨26, true, (176661/1000000)⟩, ⟨136, true, (142829/1000000)⟩, ⟨256, true, (6997/50000)⟩, ⟨47, true, (78411/500000)⟩, ⟨478, true, (16121/62500)⟩, ⟨36, true, (145823/1000000)⟩, ⟨58, true, (411919/1000000)⟩, ⟨679, true, (129417/1000000)⟩, ⟨479, true, (9643/62500)⟩, ⟨168, true, (169599/1000000)⟩, ⟨568, true, (36837/250000)⟩, ⟨789, true, (43143/200000)⟩, ⟨379, true, (185489/1000000)⟩, ⟨468, true, (60419/500000)⟩, ⟨137, true, (7787/50000)⟩, ⟨127, true, (16433/100000)⟩, ⟨18, true, (36891/125000)⟩, ⟨589, true, (6301/40000)⟩, ⟨349, true, (44371/100000)⟩, ⟨347, true, (413191/1000000)⟩, ⟨59, true, (493/1600)⟩, ⟨37, true, (331821/1000000)⟩, ⟨126, true, (329637/1000000)⟩, ⟨67, true, (183821/1000000)⟩, ⟨237, false, (230833/500000)⟩, ⟨269, false, (458727/1000000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨39, false, (77981/100000)⟩, ⟨235, true, (234099/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨236, false, (144907/500000)⟩, ⟨36, false, (73027/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨14, false, (337833/500000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (356102116359/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 37, 38, 44, 48, 49, 52, 55, 57, 58, 59, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [4, 85, 76], ⟨29, true, (376873/1000000)⟩⟩, ⟨.polynomial 110, [14, 8, 74], ⟨34, true, (120967/250000)⟩⟩, ⟨.polynomial 90, [15, 88, 72], ⟨38, true, (331823/1000000)⟩⟩, ⟨.polynomial 92, [32, 88, 23], ⟨39, true, (61031/100000)⟩⟩, ⟨.polynomial 43, [15, 92, 70], ⟨14, true, (171411/500000)⟩⟩, ⟨.polynomial 44, [16, 90, 21], ⟨49, true, (40411/100000)⟩⟩, ⟨.polynomial 111, [37, 91, 21], ⟨69, true, (203119/500000)⟩⟩, ⟨.polynomial 45, [8, 92, 26], ⟨89, true, (567619/1000000)⟩⟩]
def state31 : List Endpoint := [⟨89, true, (567619/1000000)⟩, ⟨69, true, (203119/500000)⟩, ⟨49, true, (40411/100000)⟩, ⟨14, true, (171411/500000)⟩, ⟨39, true, (61031/100000)⟩, ⟨38, true, (331823/1000000)⟩, ⟨34, true, (120967/250000)⟩, ⟨29, true, (376873/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 93, [40, 48, 30], ⟨123, false, (566443/1000000)⟩⟩, ⟨.polynomial 94, [51, 42, 78], ⟨239, false, (655541/1000000)⟩⟩, ⟨.polynomial 95, [89, 87, 31], ⟨248, true, (153419/500000)⟩⟩, ⟨.polynomial 46, [21, 88, 29], ⟨258, true, (5942/15625)⟩⟩, ⟨.polynomial 96, [42, 89, 29], ⟨128, true, (148059/250000)⟩⟩, ⟨.polynomial 97, [53, 0, 76], ⟨278, true, (424719/1000000)⟩⟩, ⟨.polynomial 47, [37, 90, 76], ⟨129, true, (35033/100000)⟩⟩, ⟨.polynomial 112, [2, 69, 18], ⟨289, true, (546773/1000000)⟩⟩]
def state32 : List Endpoint := [⟨289, true, (546773/1000000)⟩, ⟨129, true, (35033/100000)⟩, ⟨278, true, (424719/1000000)⟩, ⟨128, true, (148059/250000)⟩, ⟨258, true, (5942/15625)⟩, ⟨248, true, (153419/500000)⟩, ⟨239, false, (655541/1000000)⟩, ⟨123, false, (566443/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 51, [25, 86, 33], ⟨138, true, (101357/250000)⟩⟩, ⟨.polynomial 52, [83, 29, 80], ⟨148, true, (13873/31250)⟩⟩, ⟨.polynomial 113, [83, 24, 81], ⟨158, true, (427523/1000000)⟩⟩, ⟨.polynomial 53, [1, 67], ⟨489, true, (181787/1000000)⟩⟩, ⟨.polynomial 114, [23, 69], ⟨149, true, (31171/200000)⟩⟩, ⟨.polynomial 54, [12], ⟨234, false, (566443/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [82, 99, 108, 30, 21, 75], ⟨269, false, (455993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [83, 100, 109, 31, 28, 12], ⟨468, true, (126999/1000000)⟩⟩]
def state33 : List Endpoint := [⟨468, true, (126999/1000000)⟩, ⟨269, false, (455993/1000000)⟩, ⟨234, false, (566443/1000000)⟩, ⟨149, true, (31171/200000)⟩, ⟨489, true, (181787/1000000)⟩, ⟨158, true, (427523/1000000)⟩, ⟨148, true, (13873/31250)⟩, ⟨138, true, (101357/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [84, 101, 110, 32, 38, 12], ⟨568, true, (76591/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 102, 111, 33, 113, 48, 88], ⟨167, true, (13349/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [86, 103, 112, 34, 50, 13], ⟨168, true, (85791/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [87, 104, 113, 35, 28, 13], ⟨678, true, (66093/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [88, 105, 114, 36, 20, 12], ⟨689, true, (5387/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [88, 105, 114, 33, 29, 85], ⟨78, false, (401997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [89, 106, 115, 34, 91, 20], ⟨237, false, (227547/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [90, 107, 116, 35, 44, 114, 100], ⟨367, true, (51879/500000)⟩⟩]
def state34 : List Endpoint := [⟨367, true, (51879/500000)⟩, ⟨237, false, (227547/500000)⟩, ⟨78, false, (401997/1000000)⟩, ⟨689, true, (5387/25000)⟩, ⟨678, true, (66093/500000)⟩, ⟨168, true, (85791/500000)⟩, ⟨167, true, (13349/125000)⟩, ⟨568, true, (76591/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [91, 108, 117, 36, 26, 110], ⟨479, true, (15483/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [92, 109, 118, 37, 26, 35], ⟨679, true, (16689/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [93, 110, 119, 38, 26, 18], ⟨789, true, (45393/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [93, 105, 121, 48, 30, 109, 17], ⟨146, true, (17463/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [94, 106, 122, 49, 47, 63, 48], ⟨467, true, (14571/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [95, 107, 123, 50, 31, 63, 17], ⟨469, true, (135427/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [95, 104, 126, 49, 66, 105, 102], ⟨579, true, (12261/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [17, 112, 118, 122, 43, 68, 50], ⟨67, true, (23893/125000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (23893/125000)⟩, ⟨579, true, (12261/100000)⟩, ⟨469, true, (135427/500000)⟩, ⟨467, true, (14571/62500)⟩, ⟨146, true, (17463/40000)⟩, ⟨789, true, (45393/200000)⟩, ⟨679, true, (16689/125000)⟩, ⟨479, true, (15483/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [18, 113, 119, 123, 39, 36, 34], ⟨69, true, (419671/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [95, 103, 117, 64, 30, 23, 21], ⟨478, true, (51631/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [96, 104, 118, 65, 30, 23, 67], ⟨578, true, (254713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [81, 6, 11, 116, 88, 38, 131], ⟨16, true, (104067/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [82, 7, 12, 117, 118, 66], ⟨136, true, (143729/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [95, 16, 114, 115, 91, 32, 30], ⟨126, true, (334233/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [95, 109, 4, 112, 126, 33], ⟨127, true, (829/5000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [96, 110, 5, 113, 121, 30], ⟨137, true, (157597/1000000)⟩⟩]
def state36 : List Endpoint := [⟨137, true, (157597/1000000)⟩, ⟨127, true, (829/5000)⟩, ⟨126, true, (334233/1000000)⟩, ⟨136, true, (143729/1000000)⟩, ⟨16, true, (104067/500000)⟩, ⟨578, true, (254713/1000000)⟩, ⟨478, true, (51631/200000)⟩, ⟨69, true, (419671/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨137, true, (157597/1000000)⟩, ⟨127, true, (829/5000)⟩, ⟨126, true, (334233/1000000)⟩, ⟨136, true, (143729/1000000)⟩, ⟨16, true, (104067/500000)⟩, ⟨578, true, (254713/1000000)⟩, ⟨478, true, (51631/200000)⟩, ⟨69, true, (419671/1000000)⟩, ⟨67, true, (23893/125000)⟩, ⟨579, true, (12261/100000)⟩, ⟨469, true, (135427/500000)⟩, ⟨467, true, (14571/62500)⟩, ⟨146, true, (17463/40000)⟩, ⟨789, true, (45393/200000)⟩, ⟨679, true, (16689/125000)⟩, ⟨479, true, (15483/100000)⟩, ⟨367, true, (51879/500000)⟩, ⟨237, false, (227547/500000)⟩, ⟨78, false, (401997/1000000)⟩, ⟨689, true, (5387/25000)⟩, ⟨678, true, (66093/500000)⟩, ⟨168, true, (85791/500000)⟩, ⟨167, true, (13349/125000)⟩, ⟨568, true, (76591/500000)⟩, ⟨468, true, (126999/1000000)⟩, ⟨269, false, (455993/1000000)⟩, ⟨149, true, (31171/200000)⟩, ⟨278, true, (424719/1000000)⟩, ⟨14, true, (171411/500000)⟩, ⟨39, true, (61031/100000)⟩, ⟨38, true, (331823/1000000)⟩, ⟨34, true, (120967/250000)⟩, ⟨29, true, (376873/1000000)⟩, ⟨28, true, (362661/1000000)⟩, ⟨78, true, (32363/125000)⟩, ⟨269, true, (124653/500000)⟩, ⟨189, true, (26629/62500)⟩, ⟨27, true, (190873/1000000)⟩, ⟨48, true, (174981/500000)⟩, ⟨26, true, (176661/1000000)⟩, ⟨256, true, (6997/50000)⟩, ⟨47, true, (78411/500000)⟩, ⟨58, true, (411919/1000000)⟩, ⟨379, true, (185489/1000000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨39, false, (77981/100000)⟩, ⟨235, true, (234099/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨36, false, (73027/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 34, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 58, 59, 62, 68, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138, 139, 140, 141] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [57, 13, 70, 71, 54, 30, 29], ⟨37, true, (338137/1000000)⟩⟩, ⟨.polynomial 57, [0, 93, 44], ⟨39, true, (308313/500000)⟩⟩, ⟨.polynomial 58, [43, 94, 17], ⟨49, true, (101163/250000)⟩⟩, ⟨.polynomial 59, [98, 95, 12], ⟨59, true, (30861/100000)⟩⟩, ⟨.polynomial 61, [90, 89, 28], ⟨248, true, (312999/1000000)⟩⟩, ⟨.polynomial 62, [45, 90, 28], ⟨258, true, (193061/500000)⟩⟩, ⟨.polynomial 63, [8, 91, 27], ⟨128, true, (119763/200000)⟩⟩, ⟨.polynomial 3, [8, 91, 77], ⟨129, true, (1759/5000)⟩⟩]
def state37 : List Endpoint := [⟨129, true, (1759/5000)⟩, ⟨128, true, (119763/200000)⟩, ⟨258, true, (193061/500000)⟩, ⟨248, true, (312999/1000000)⟩, ⟨59, true, (30861/100000)⟩, ⟨49, true, (101163/250000)⟩, ⟨39, true, (308313/500000)⟩, ⟨37, true, (338137/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 100, [93, 43, 27], ⟨289, true, (278893/500000)⟩⟩, ⟨.polynomial 65, [90, 25, 20], ⟨347, true, (214947/500000)⟩⟩, ⟨.polynomial 66, [91, 87, 20], ⟨349, true, (228427/500000)⟩⟩, ⟨.polynomial 67, [14, 89, 32], ⟨138, true, (408311/1000000)⟩⟩, ⟨.polynomial 68, [12, 55, 82], ⟨139, true, (218043/500000)⟩⟩, ⟨.polynomial 69, [29, 91, 33], ⟨378, true, (20559/62500)⟩⟩, ⟨.polynomial 70, [88, 20, 85], ⟨148, true, (88831/200000)⟩⟩, ⟨.polynomial 71, [88, 20, 86], ⟨158, true, (440713/1000000)⟩⟩]
def state38 : List Endpoint := [⟨158, true, (440713/1000000)⟩, ⟨148, true, (88831/200000)⟩, ⟨378, true, (20559/62500)⟩, ⟨139, true, (218043/500000)⟩, ⟨138, true, (408311/1000000)⟩, ⟨349, true, (228427/500000)⟩, ⟨347, true, (214947/500000)⟩, ⟨289, true, (278893/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 72, [38, 86, 30], ⟨169, true, (41663/125000)⟩⟩, ⟨.polynomial 101, [50, 14, 49, 55, 82], ⟨24, true, (2169/6250)⟩⟩, ⟨.polynomial 74, [109, 5, 73, 7, 79], ⟨239, true, (72227/250000)⟩⟩, ⟨.polynomial 115, [95, 45, 94, 4, 72], ⟨489, true, (36471/200000)⟩⟩, ⟨.polynomial 76, [96, 92, 95, 4, 73], ⟨589, true, (81103/500000)⟩⟩, ⟨.polynomial 77, [75, 6, 49, 9, 82], ⟨18, true, (306033/1000000)⟩⟩, ⟨.polynomial 15, [109, 93, 15, 96, 80], ⟨127, true, (166743/1000000)⟩⟩, ⟨.polynomial 16, [105, 94, 11, 97, 81], ⟨137, true, (15801/100000)⟩⟩]
def state39 : List Endpoint := [⟨137, true, (15801/100000)⟩, ⟨127, true, (166743/1000000)⟩, ⟨18, true, (306033/1000000)⟩, ⟨589, true, (81103/500000)⟩, ⟨489, true, (36471/200000)⟩, ⟨239, true, (72227/250000)⟩, ⟨24, true, (2169/6250)⟩, ⟨169, true, (41663/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 17, [76, 49, 63, 101, 31], ⟨236, false, (139121/500000)⟩⟩, ⟨.polynomial 80, [24, 109, 117, 69, 81], ⟨379, true, (187659/1000000)⟩⟩, ⟨.polynomial 20, [60, 110, 118, 53, 82], ⟨789, true, (234923/1000000)⟩⟩, ⟨.polynomial 116, [26, 101, 68, 3, 75], ⟨17, true, (18687/200000)⟩⟩, ⟨.polynomial 82, [66, 113, 121, 23, 96], ⟨468, true, (128191/1000000)⟩⟩, ⟨.polynomial 21, [71, 114, 122, 23, 97], ⟨568, true, (15431/100000)⟩⟩, ⟨.polynomial 103, [8, 115, 123, 23, 98], ⟨168, true, (87481/500000)⟩⟩, ⟨.polynomial 117, [63, 20, 28, 12, 77], ⟨249, true, (370709/1000000)⟩⟩]
def state40 : List Endpoint := [⟨249, true, (370709/1000000)⟩, ⟨168, true, (87481/500000)⟩, ⟨568, true, (15431/100000)⟩, ⟨468, true, (128191/1000000)⟩, ⟨17, true, (18687/200000)⟩, ⟨789, true, (234923/1000000)⟩, ⟨379, true, (187659/1000000)⟩, ⟨236, false, (139121/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 22, [29, 116, 124, 0, 99], ⟨479, true, (31583/200000)⟩⟩, ⟨.polynomial 104, [40, 117, 125, 68, 100], ⟨679, true, (17031/125000)⟩⟩, ⟨.polynomial 83, [19, 132, 22, 131, 114, 130, 95], ⟨58, true, (424107/1000000)⟩⟩, ⟨.polynomial 118, [30, 127, 15, 72, 26, 76, 53], ⟨249, true, (376591/1000000)⟩⟩, ⟨.polynomial 119, [30, 128, 15, 73, 27, 131, 54], ⟨259, true, (59077/200000)⟩⟩, ⟨.polynomial 85, [2, 121, 16, 74, 33, 64, 102], ⟨257, true, (25093/100000)⟩⟩, ⟨.polynomial 86, [115, 71, 45, 127, 36, 123, 100], ⟨36, true, (37717/250000)⟩⟩, ⟨.polynomial 105, [22, 128, 116, 32, 26, 124, 101], ⟨136, true, (4611/31250)⟩⟩]
def state41 : List Endpoint := [⟨136, true, (4611/31250)⟩, ⟨36, true, (37717/250000)⟩, ⟨257, true, (25093/100000)⟩, ⟨259, true, (59077/200000)⟩, ⟨249, true, (376591/1000000)⟩, ⟨58, true, (424107/1000000)⟩, ⟨679, true, (17031/125000)⟩, ⟨479, true, (31583/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨136, true, (4611/31250)⟩, ⟨36, true, (37717/250000)⟩, ⟨257, true, (25093/100000)⟩, ⟨259, true, (59077/200000)⟩, ⟨249, true, (376591/1000000)⟩, ⟨58, true, (424107/1000000)⟩, ⟨679, true, (17031/125000)⟩, ⟨479, true, (31583/200000)⟩, ⟨168, true, (87481/500000)⟩, ⟨568, true, (15431/100000)⟩, ⟨468, true, (128191/1000000)⟩, ⟨17, true, (18687/200000)⟩, ⟨789, true, (234923/1000000)⟩, ⟨379, true, (187659/1000000)⟩, ⟨236, false, (139121/500000)⟩, ⟨137, true, (15801/100000)⟩, ⟨127, true, (166743/1000000)⟩, ⟨18, true, (306033/1000000)⟩, ⟨589, true, (81103/500000)⟩, ⟨239, true, (72227/250000)⟩, ⟨24, true, (2169/6250)⟩, ⟨148, true, (88831/200000)⟩, ⟨378, true, (20559/62500)⟩, ⟨349, true, (228427/500000)⟩, ⟨347, true, (214947/500000)⟩, ⟨289, true, (278893/500000)⟩, ⟨129, true, (1759/5000)⟩, ⟨128, true, (119763/200000)⟩, ⟨248, true, (312999/1000000)⟩, ⟨59, true, (30861/100000)⟩, ⟨39, true, (308313/500000)⟩, ⟨37, true, (338137/1000000)⟩, ⟨126, true, (334233/1000000)⟩, ⟨16, true, (104067/500000)⟩, ⟨67, true, (23893/125000)⟩, ⟨469, true, (135427/500000)⟩, ⟨146, true, (17463/40000)⟩, ⟨237, false, (227547/500000)⟩, ⟨167, true, (13349/125000)⟩, ⟨269, false, (455993/1000000)⟩, ⟨14, true, (171411/500000)⟩, ⟨34, true, (120967/250000)⟩, ⟨29, true, (376873/1000000)⟩, ⟨28, true, (362661/1000000)⟩, ⟨189, true, (26629/62500)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨39, false, (77981/100000)⟩, ⟨235, true, (234099/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨36, false, (73027/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (564417/1000000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 29, 30, 31, 32, 33, 35, 36, 38, 39, 42, 44, 48, 50, 52, 57, 62, 65, 68, 71, 72, 73, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138, 139] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 28, [75, 25, 72, 4, 21, 85, 64], ⟨478, true, (27189/100000)⟩⟩, ⟨.polynomial 29, [98, 16, 51, 56, 97, 84, 62], ⟨47, true, (39339/250000)⟩⟩, ⟨.polynomial 88, [91, 2, 54, 58, 89, 82, 64], ⟨256, true, (141133/1000000)⟩⟩, ⟨.polynomial 106, [30, 81, 47, 94, 29, 82, 66], ⟨136, true, (74233/500000)⟩⟩, ⟨.polynomial 31, [90, 34, 98, 23, 47, 82, 64], ⟨26, true, (91073/500000)⟩⟩, ⟨.polynomial 107, [104, 15, 22, 92, 48, 41, 51], ⟨46, true, (51177/200000)⟩⟩, ⟨.polynomial 120, [49, 13, 31, 4, 48, 5, 72], ⟨247, true, (308263/1000000)⟩⟩, ⟨.polynomial 89, [28, 9, 34, 57, 35, 81, 72], ⟨578, true, (51331/200000)⟩⟩]
def state42 : List Endpoint := [⟨578, true, (51331/200000)⟩, ⟨247, true, (308263/1000000)⟩, ⟨46, true, (51177/200000)⟩, ⟨26, true, (91073/500000)⟩, ⟨136, true, (74233/500000)⟩, ⟨256, true, (141133/1000000)⟩, ⟨47, true, (39339/250000)⟩, ⟨478, true, (27189/100000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 108, [93, 41, 101, 40, 50, 46, 65], ⟨169, true, (167549/500000)⟩⟩, ⟨.polynomial 34, [29, 81, 37, 20, 52, 84, 60], ⟨48, true, (45701/125000)⟩⟩, ⟨.polynomial 35, [95, 27, 103, 37, 52, 82, 68], ⟨27, true, (197321/1000000)⟩⟩, ⟨.polynomial 35, [96, 28, 104, 38, 53, 83, 68], ⟨189, true, (440457/1000000)⟩⟩, ⟨.polynomial 38, [104, 3, 100, 90, 68, 47, 74], ⟨269, true, (128463/500000)⟩⟩, ⟨.polynomial 109, [54, 85, 53, 35, 68, 12, 75], ⟨78, true, (270929/1000000)⟩⟩, ⟨.polynomial 41, [9, 108, 100], ⟨28, true, (184073/500000)⟩⟩, ⟨.polynomial 42, [4, 108, 100], ⟨29, true, (383321/1000000)⟩⟩]
def state43 : List Endpoint := [⟨29, true, (383321/1000000)⟩, ⟨28, true, (184073/500000)⟩, ⟨78, true, (270929/1000000)⟩, ⟨269, true, (128463/500000)⟩, ⟨189, true, (440457/1000000)⟩, ⟨27, true, (197321/1000000)⟩, ⟨48, true, (45701/125000)⟩, ⟨169, true, (167549/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 110, [17, 10, 98], ⟨34, true, (499753/1000000)⟩⟩, ⟨.polynomial 90, [18, 111, 96], ⟨38, true, (84217/250000)⟩⟩, ⟨.polynomial 92, [49, 111, 31], ⟨39, true, (154699/250000)⟩⟩, ⟨.polynomial 43, [17, 30, 94], ⟨14, true, (343791/1000000)⟩⟩, ⟨.polynomial 44, [18, 113, 27], ⟨49, true, (408271/1000000)⟩⟩, ⟨.polynomial 121, [117, 32, 95], ⟨15, true, (55887/200000)⟩⟩, ⟨.polynomial 111, [56, 115, 28], ⟨69, true, (52549/125000)⟩⟩, ⟨.polynomial 45, [9, 116, 35], ⟨89, true, (149713/250000)⟩⟩]
def state44 : List Endpoint := [⟨89, true, (149713/250000)⟩, ⟨69, true, (52549/125000)⟩, ⟨15, true, (55887/200000)⟩, ⟨49, true, (408271/1000000)⟩, ⟨14, true, (343791/1000000)⟩, ⟨39, true, (154699/250000)⟩, ⟨38, true, (84217/250000)⟩, ⟨34, true, (499753/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 93, [61, 75, 39], ⟨123, false, (557601/1000000)⟩⟩, ⟨.polynomial 94, [39, 64, 103], ⟨239, false, (128247/200000)⟩⟩, ⟨.polynomial 122, [19, 42, 101], ⟨124, true, (284003/500000)⟩⟩, ⟨.polynomial 95, [114, 113, 37], ⟨248, true, (314191/1000000)⟩⟩, ⟨.polynomial 46, [25, 114, 37], ⟨258, true, (388443/1000000)⟩⟩, ⟨.polynomial 96, [61, 115, 37], ⟨128, true, (120439/200000)⟩⟩, ⟨.polynomial 97, [81, 0, 102], ⟨278, true, (217339/500000)⟩⟩, ⟨.polynomial 47, [47, 116, 102], ⟨129, true, (352743/1000000)⟩⟩]
def state45 : List Endpoint := [⟨129, true, (352743/1000000)⟩, ⟨278, true, (217339/500000)⟩, ⟨128, true, (120439/200000)⟩, ⟨258, true, (388443/1000000)⟩, ⟨248, true, (314191/1000000)⟩, ⟨124, true, (284003/500000)⟩, ⟨239, false, (128247/200000)⟩, ⟨123, false, (557601/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨129, true, (352743/1000000)⟩, ⟨278, true, (217339/500000)⟩, ⟨128, true, (120439/200000)⟩, ⟨258, true, (388443/1000000)⟩, ⟨248, true, (314191/1000000)⟩, ⟨124, true, (284003/500000)⟩, ⟨239, false, (128247/200000)⟩, ⟨123, false, (557601/1000000)⟩, ⟨89, true, (149713/250000)⟩, ⟨69, true, (52549/125000)⟩, ⟨15, true, (55887/200000)⟩, ⟨49, true, (408271/1000000)⟩, ⟨14, true, (343791/1000000)⟩, ⟨39, true, (154699/250000)⟩, ⟨38, true, (84217/250000)⟩, ⟨34, true, (499753/1000000)⟩, ⟨29, true, (383321/1000000)⟩, ⟨28, true, (184073/500000)⟩, ⟨78, true, (270929/1000000)⟩, ⟨269, true, (128463/500000)⟩, ⟨189, true, (440457/1000000)⟩, ⟨27, true, (197321/1000000)⟩, ⟨48, true, (45701/125000)⟩, ⟨578, true, (51331/200000)⟩, ⟨247, true, (308263/1000000)⟩, ⟨26, true, (91073/500000)⟩, ⟨136, true, (74233/500000)⟩, ⟨256, true, (141133/1000000)⟩, ⟨47, true, (39339/250000)⟩, ⟨478, true, (27189/100000)⟩, ⟨36, true, (37717/250000)⟩, ⟨259, true, (59077/200000)⟩, ⟨249, true, (376591/1000000)⟩, ⟨58, true, (424107/1000000)⟩, ⟨168, true, (87481/500000)⟩, ⟨17, true, (18687/200000)⟩, ⟨379, true, (187659/1000000)⟩, ⟨127, true, (166743/1000000)⟩, ⟨18, true, (306033/1000000)⟩, ⟨589, true, (81103/500000)⟩, ⟨349, true, (228427/500000)⟩, ⟨347, true, (214947/500000)⟩, ⟨59, true, (30861/100000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨39, false, (77981/100000)⟩, ⟨235, true, (234099/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨36, false, (73027/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 33, 35, 36, 37, 40, 43, 45, 48, 49, 50, 55, 56, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 112, [2, 61, 20], ⟨289, true, (4569/8000)⟩⟩, ⟨.polynomial 51, [27, 77, 35], ⟨138, true, (104107/250000)⟩⟩, ⟨.polynomial 52, [74, 31, 71], ⟨148, true, (45789/100000)⟩⟩, ⟨.polynomial 113, [74, 26, 72], ⟨158, true, (88531/200000)⟩⟩, ⟨.polynomial 53, [1, 59], ⟨489, true, (187501/1000000)⟩⟩, ⟨.polynomial 114, [25, 61], ⟨149, true, (1007/6250)⟩⟩, ⟨.polynomial 54, [13], ⟨234, false, (557601/1000000)⟩⟩, ⟨.polynomial 55, [17], ⟨13, true, (55887/200000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (55887/200000)⟩, ⟨234, false, (557601/1000000)⟩, ⟨149, true, (1007/6250)⟩, ⟨489, true, (187501/1000000)⟩, ⟨158, true, (88531/200000)⟩, ⟨148, true, (45789/100000)⟩, ⟨138, true, (104107/250000)⟩, ⟨289, true, (4569/8000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [74, 91, 98, 33, 24, 68], ⟨269, false, (227373/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [75, 92, 99, 34, 31, 13], ⟨468, true, (65723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [76, 93, 100, 35, 43, 13], ⟨568, true, (31423/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [77, 94, 101, 36, 46, 48, 80], ⟨167, true, (107343/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [78, 95, 102, 37, 50, 14], ⟨168, true, (2744/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [79, 96, 103, 38, 31, 14], ⟨678, true, (136437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [80, 97, 104, 39, 22, 13], ⟨689, true, (56557/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [80, 97, 104, 36, 32, 78], ⟨78, false, (5011/12500)⟩⟩]
def state47 : List Endpoint := [⟨78, false, (5011/12500)⟩, ⟨689, true, (56557/250000)⟩, ⟨678, true, (136437/1000000)⟩, ⟨168, true, (2744/15625)⟩, ⟨167, true, (107343/1000000)⟩, ⟨568, true, (31423/200000)⟩, ⟨468, true, (65723/500000)⟩, ⟨269, false, (227373/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [81, 98, 105, 37, 83, 22], ⟨237, false, (89323/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [82, 99, 106, 38, 47, 104, 92], ⟨367, true, (20957/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [83, 100, 107, 39, 29, 50], ⟨479, true, (3197/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [84, 101, 108, 40, 61, 50], ⟨579, true, (61507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [85, 102, 109, 41, 29, 39], ⟨679, true, (137947/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [86, 103, 110, 42, 29, 20], ⟨789, true, (119143/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [86, 98, 112, 52, 34, 102, 19], ⟨146, true, (442249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [87, 99, 113, 53, 51, 64, 52], ⟨467, true, (120829/500000)⟩⟩]
def state48 : List Endpoint := [⟨467, true, (120829/500000)⟩, ⟨146, true, (442249/1000000)⟩, ⟨789, true, (119143/500000)⟩, ⟨679, true, (137947/1000000)⟩, ⟨579, true, (61507/500000)⟩, ⟨479, true, (3197/20000)⟩, ⟨367, true, (20957/200000)⟩, ⟨237, false, (89323/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [88, 100, 114, 54, 35, 64, 19], ⟨469, true, (277649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [18, 104, 109, 112, 41, 38, 36], ⟨69, true, (106689/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [87, 94, 108, 63, 29, 22, 65], ⟨578, true, (13107/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [74, 3, 9, 106, 19, 39, 62], ⟨16, true, (211723/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [85, 13, 103, 104, 81, 30, 28], ⟨126, true, (33601/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [85, 98, 58, 101, 34, 31], ⟨127, true, (83871/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [86, 99, 59, 102, 110, 28], ⟨137, true, (79587/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [86, 9, 99, 100, 23, 45, 44], ⟨37, true, (340521/1000000)⟩⟩]
def state49 : List Endpoint := [⟨37, true, (340521/1000000)⟩, ⟨137, true, (79587/500000)⟩, ⟨127, true, (83871/500000)⟩, ⟨126, true, (33601/100000)⟩, ⟨16, true, (211723/1000000)⟩, ⟨578, true, (13107/50000)⟩, ⟨69, true, (106689/250000)⟩, ⟨469, true, (277649/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 57, [0, 121, 68], ⟨39, true, (31059/50000)⟩⟩, ⟨.polynomial 58, [61, 122, 14], ⟨49, true, (205103/500000)⟩⟩, ⟨.polynomial 59, [126, 123, 14], ⟨59, true, (154507/500000)⟩⟩, ⟨.polynomial 123, [59, 5, 107], ⟨124, true, (113801/200000)⟩⟩, ⟨.polynomial 61, [120, 119, 26], ⟨248, true, (158723/500000)⟩⟩, ⟨.polynomial 62, [64, 120, 26], ⟨258, true, (24453/62500)⟩⟩, ⟨.polynomial 63, [9, 121, 25], ⟨128, true, (302313/500000)⟩⟩, ⟨.polynomial 3, [9, 121, 107], ⟨129, true, (176871/500000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (176871/500000)⟩, ⟨128, true, (302313/500000)⟩, ⟨258, true, (24453/62500)⟩, ⟨248, true, (158723/500000)⟩, ⟨124, true, (113801/200000)⟩, ⟨59, true, (154507/500000)⟩, ⟨49, true, (205103/500000)⟩, ⟨39, true, (31059/50000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨129, true, (176871/500000)⟩, ⟨128, true, (302313/500000)⟩, ⟨258, true, (24453/62500)⟩, ⟨248, true, (158723/500000)⟩, ⟨124, true, (113801/200000)⟩, ⟨59, true, (154507/500000)⟩, ⟨49, true, (205103/500000)⟩, ⟨39, true, (31059/50000)⟩, ⟨37, true, (340521/1000000)⟩, ⟨137, true, (79587/500000)⟩, ⟨126, true, (33601/100000)⟩, ⟨16, true, (211723/1000000)⟩, ⟨578, true, (13107/50000)⟩, ⟨69, true, (106689/250000)⟩, ⟨469, true, (277649/1000000)⟩, ⟨467, true, (120829/500000)⟩, ⟨146, true, (442249/1000000)⟩, ⟨679, true, (137947/1000000)⟩, ⟨367, true, (20957/200000)⟩, ⟨237, false, (89323/200000)⟩, ⟨78, false, (5011/12500)⟩, ⟨689, true, (56557/250000)⟩, ⟨678, true, (136437/1000000)⟩, ⟨168, true, (2744/15625)⟩, ⟨167, true, (107343/1000000)⟩, ⟨269, false, (227373/500000)⟩, ⟨13, true, (55887/200000)⟩, ⟨149, true, (1007/6250)⟩, ⟨148, true, (45789/100000)⟩, ⟨278, true, (217339/500000)⟩, ⟨15, true, (55887/200000)⟩, ⟨14, true, (343791/1000000)⟩, ⟨38, true, (84217/250000)⟩, ⟨34, true, (499753/1000000)⟩, ⟨29, true, (383321/1000000)⟩, ⟨28, true, (184073/500000)⟩, ⟨78, true, (270929/1000000)⟩, ⟨269, true, (128463/500000)⟩, ⟨189, true, (440457/1000000)⟩, ⟨27, true, (197321/1000000)⟩, ⟨48, true, (45701/125000)⟩, ⟨26, true, (91073/500000)⟩, ⟨136, true, (74233/500000)⟩, ⟨47, true, (39339/250000)⟩, ⟨259, true, (59077/200000)⟩, ⟨58, true, (424107/1000000)⟩, ⟨379, true, (187659/1000000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨39, false, (77981/100000)⟩, ⟨235, true, (234099/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨36, false, (73027/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 37, 41, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 68, 71, 73, 76, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 100, [87, 37, 21], ⟨289, true, (288077/500000)⟩⟩, ⟨.polynomial 65, [84, 19, 16], ⟨347, true, (439443/1000000)⟩⟩, ⟨.polynomial 66, [85, 81, 16], ⟨349, true, (463649/1000000)⟩⟩, ⟨.polynomial 67, [45, 83, 26], ⟨138, true, (208541/500000)⟩⟩, ⟨.polynomial 68, [13, 50, 76], ⟨139, true, (439833/1000000)⟩⟩, ⟨.polynomial 69, [23, 85, 27], ⟨378, true, (167111/500000)⟩⟩, ⟨.polynomial 124, [86, 85, 27], ⟨389, true, (103057/250000)⟩⟩, ⟨.polynomial 71, [82, 19, 80], ⟨158, true, (22407/50000)⟩⟩]
def state51 : List Endpoint := [⟨158, true, (22407/50000)⟩, ⟨389, true, (103057/250000)⟩, ⟨378, true, (167111/500000)⟩, ⟨139, true, (439833/1000000)⟩, ⟨138, true, (208541/500000)⟩, ⟨349, true, (463649/1000000)⟩, ⟨347, true, (439443/1000000)⟩, ⟨289, true, (288077/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 72, [32, 80, 25], ⟨169, true, (33829/100000)⟩⟩, ⟨.polynomial 101, [44, 15, 43, 49, 76], ⟨24, true, (362631/1000000)⟩⟩, ⟨.polynomial 74, [102, 5, 67, 7, 73], ⟨239, true, (292319/1000000)⟩⟩, ⟨.polynomial 115, [89, 38, 88, 39, 67], ⟨489, true, (18813/100000)⟩⟩, ⟨.polynomial 76, [90, 86, 89, 4, 68], ⟨589, true, (10279/62500)⟩⟩, ⟨.polynomial 77, [39, 41, 44, 9, 76], ⟨18, true, (39333/125000)⟩⟩, ⟨.polynomial 125, [45, 87, 0, 90, 74], ⟨17, true, (47193/500000)⟩⟩, ⟨.polynomial 15, [19, 88, 16, 91, 75], ⟨127, true, (84117/500000)⟩⟩]
def state52 : List Endpoint := [⟨127, true, (84117/500000)⟩, ⟨17, true, (47193/500000)⟩, ⟨18, true, (39333/125000)⟩, ⟨589, true, (10279/62500)⟩, ⟨489, true, (18813/100000)⟩, ⟨239, true, (292319/1000000)⟩, ⟨24, true, (362631/1000000)⟩, ⟨169, true, (33829/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 16, [100, 89, 12, 92, 76], ⟨137, true, (159267/1000000)⟩⟩, ⟨.polynomial 17, [72, 42, 58, 96, 30], ⟨236, false, (271573/1000000)⟩⟩, ⟨.polynomial 80, [26, 104, 111, 65, 76], ⟨379, true, (188479/1000000)⟩⟩, ⟨.polynomial 20, [55, 105, 112, 48, 77], ⟨789, true, (121239/500000)⟩⟩, ⟨.polynomial 82, [60, 107, 114, 23, 90], ⟨468, true, (33019/250000)⟩⟩, ⟨.polynomial 21, [66, 108, 115, 23, 91], ⟨568, true, (78829/500000)⟩⟩, ⟨.polynomial 103, [8, 109, 116, 23, 92], ⟨168, true, (35551/200000)⟩⟩, ⟨.polynomial 117, [57, 20, 29, 12, 72], ⟨249, true, (381679/1000000)⟩⟩]
def state53 : List Endpoint := [⟨249, true, (381679/1000000)⟩, ⟨168, true, (35551/200000)⟩, ⟨568, true, (78829/500000)⟩, ⟨468, true, (33019/250000)⟩, ⟨789, true, (121239/500000)⟩, ⟨379, true, (188479/1000000)⟩, ⟨236, false, (271573/1000000)⟩, ⟨137, true, (159267/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 22, [30, 110, 117, 0, 93], ⟨479, true, (161281/1000000)⟩⟩, ⟨.polynomial 126, [30, 111, 118, 69, 94], ⟨579, true, (15387/125000)⟩⟩, ⟨.polynomial 127, [33, 13, 31, 19, 93], ⟨359, true, (285891/1000000)⟩⟩, ⟨.polynomial 83, [55, 125, 23, 124, 109, 57, 90], ⟨58, true, (217719/500000)⟩⟩, ⟨.polynomial 118, [31, 121, 16, 67, 27, 71, 48], ⟨249, true, (392401/1000000)⟩⟩, ⟨.polynomial 119, [31, 122, 16, 68, 28, 125, 49], ⟨259, true, (305379/1000000)⟩⟩, ⟨.polynomial 85, [2, 116, 17, 69, 35, 59, 97], ⟨257, true, (258147/1000000)⟩⟩, ⟨.polynomial 86, [110, 66, 44, 121, 38, 118, 95], ⟨36, true, (30543/200000)⟩⟩]
def state54 : List Endpoint := [⟨36, true, (30543/200000)⟩, ⟨257, true, (258147/1000000)⟩, ⟨259, true, (305379/1000000)⟩, ⟨249, true, (392401/1000000)⟩, ⟨58, true, (217719/500000)⟩, ⟨359, true, (285891/1000000)⟩, ⟨579, true, (15387/125000)⟩, ⟨479, true, (161281/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨36, true, (30543/200000)⟩, ⟨257, true, (258147/1000000)⟩, ⟨259, true, (305379/1000000)⟩, ⟨249, true, (392401/1000000)⟩, ⟨58, true, (217719/500000)⟩, ⟨359, true, (285891/1000000)⟩, ⟨579, true, (15387/125000)⟩, ⟨479, true, (161281/1000000)⟩, ⟨168, true, (35551/200000)⟩, ⟨568, true, (78829/500000)⟩, ⟨468, true, (33019/250000)⟩, ⟨789, true, (121239/500000)⟩, ⟨379, true, (188479/1000000)⟩, ⟨236, false, (271573/1000000)⟩, ⟨137, true, (159267/1000000)⟩, ⟨127, true, (84117/500000)⟩, ⟨17, true, (47193/500000)⟩, ⟨18, true, (39333/125000)⟩, ⟨589, true, (10279/62500)⟩, ⟨239, true, (292319/1000000)⟩, ⟨24, true, (362631/1000000)⟩, ⟨169, true, (33829/100000)⟩, ⟨389, true, (103057/250000)⟩, ⟨378, true, (167111/500000)⟩, ⟨139, true, (439833/1000000)⟩, ⟨349, true, (463649/1000000)⟩, ⟨347, true, (439443/1000000)⟩, ⟨289, true, (288077/500000)⟩, ⟨129, true, (176871/500000)⟩, ⟨128, true, (302313/500000)⟩, ⟨248, true, (158723/500000)⟩, ⟨124, true, (113801/200000)⟩, ⟨39, true, (31059/50000)⟩, ⟨37, true, (340521/1000000)⟩, ⟨126, true, (33601/100000)⟩, ⟨16, true, (211723/1000000)⟩, ⟨469, true, (277649/1000000)⟩, ⟨146, true, (442249/1000000)⟩, ⟨237, false, (89323/200000)⟩, ⟨167, true, (107343/1000000)⟩, ⟨269, false, (227373/500000)⟩, ⟨13, true, (55887/200000)⟩, ⟨148, true, (45789/100000)⟩, ⟨14, true, (343791/1000000)⟩, ⟨38, true, (84217/250000)⟩, ⟨34, true, (499753/1000000)⟩, ⟨29, true, (383321/1000000)⟩, ⟨28, true, (184073/500000)⟩, ⟨189, true, (440457/1000000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨235, true, (234099/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (115969/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 39, 40, 42, 43, 46, 48, 51, 56, 57, 58, 60, 63, 64, 65, 66, 67, 70, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 105, [21, 90, 79, 29, 24, 87, 64], ⟨136, true, (466/3125)⟩⟩, ⟨.polynomial 28, [77, 28, 74, 4, 43, 87, 66], ⟨478, true, (14067/50000)⟩⟩, ⟨.polynomial 29, [99, 16, 55, 43, 98, 86, 64], ⟨47, true, (157721/1000000)⟩⟩, ⟨.polynomial 88, [92, 2, 58, 60, 91, 84, 66], ⟨256, true, (141503/1000000)⟩⟩, ⟨.polynomial 106, [33, 83, 52, 95, 32, 84, 68], ⟨136, true, (75427/500000)⟩⟩, ⟨.polynomial 31, [92, 37, 99, 24, 52, 84, 66], ⟨26, true, (184077/1000000)⟩⟩, ⟨.polynomial 107, [105, 16, 23, 94, 53, 43, 56], ⟨46, true, (263157/1000000)⟩⟩, ⟨.polynomial 120, [54, 14, 34, 4, 53, 5, 74], ⟨247, true, (160721/500000)⟩⟩]
def state55 : List Endpoint := [⟨247, true, (160721/500000)⟩, ⟨46, true, (263157/1000000)⟩, ⟨26, true, (184077/1000000)⟩, ⟨136, true, (75427/500000)⟩, ⟨256, true, (141503/1000000)⟩, ⟨47, true, (157721/1000000)⟩, ⟨478, true, (14067/50000)⟩, ⟨136, true, (466/3125)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 89, [50, 9, 37, 61, 38, 83, 74], ⟨578, true, (265823/1000000)⟩⟩, ⟨.polynomial 108, [95, 44, 102, 43, 55, 48, 67], ⟨169, true, (340267/1000000)⟩⟩, ⟨.polynomial 34, [30, 83, 40, 26, 57, 86, 64], ⟨48, true, (187943/500000)⟩⟩, ⟨.polynomial 128, [55, 83, 33, 27, 43, 84, 78], ⟨137, true, (39857/250000)⟩⟩, ⟨.polynomial 35, [98, 29, 105, 41, 58, 85, 71], ⟨27, true, (200537/1000000)⟩⟩, ⟨.polynomial 35, [99, 30, 106, 42, 59, 86, 71], ⟨189, true, (89527/200000)⟩⟩, ⟨.polynomial 38, [106, 4, 45, 93, 71, 50, 77], ⟨269, true, (65323/250000)⟩⟩, ⟨.polynomial 109, [60, 88, 58, 38, 56, 13, 78], ⟨78, true, (55663/200000)⟩⟩]
def state56 : List Endpoint := [⟨78, true, (55663/200000)⟩, ⟨269, true, (65323/250000)⟩, ⟨189, true, (89527/200000)⟩, ⟨27, true, (200537/1000000)⟩, ⟨137, true, (39857/250000)⟩, ⟨48, true, (187943/500000)⟩, ⟨169, true, (340267/1000000)⟩, ⟨578, true, (265823/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 41, [10, 110, 103], ⟨28, true, (370077/1000000)⟩⟩, ⟨.polynomial 42, [4, 110, 103], ⟨29, true, (386537/1000000)⟩⟩, ⟨.polynomial 110, [18, 11, 101], ⟨34, true, (63609/125000)⟩⟩, ⟨.polynomial 90, [19, 113, 99], ⟨38, true, (67743/200000)⟩⟩, ⟨.polynomial 92, [53, 113, 32], ⟨39, true, (311/500)⟩⟩, ⟨.polynomial 43, [18, 37, 97], ⟨14, true, (345107/1000000)⟩⟩, ⟨.polynomial 44, [19, 115, 29], ⟨49, true, (206001/500000)⟩⟩, ⟨.polynomial 121, [119, 39, 98], ⟨15, true, (140193/500000)⟩⟩]
def state57 : List Endpoint := [⟨15, true, (140193/500000)⟩, ⟨49, true, (206001/500000)⟩, ⟨14, true, (345107/1000000)⟩, ⟨39, true, (311/500)⟩, ⟨38, true, (67743/200000)⟩, ⟨34, true, (63609/125000)⟩, ⟨29, true, (386537/1000000)⟩, ⟨28, true, (370077/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨15, true, (140193/500000)⟩, ⟨49, true, (206001/500000)⟩, ⟨14, true, (345107/1000000)⟩, ⟨39, true, (311/500)⟩, ⟨38, true, (67743/200000)⟩, ⟨34, true, (63609/125000)⟩, ⟨29, true, (386537/1000000)⟩, ⟨28, true, (370077/1000000)⟩, ⟨78, true, (55663/200000)⟩, ⟨269, true, (65323/250000)⟩, ⟨189, true, (89527/200000)⟩, ⟨27, true, (200537/1000000)⟩, ⟨137, true, (39857/250000)⟩, ⟨48, true, (187943/500000)⟩, ⟨578, true, (265823/1000000)⟩, ⟨247, true, (160721/500000)⟩, ⟨26, true, (184077/1000000)⟩, ⟨136, true, (75427/500000)⟩, ⟨256, true, (141503/1000000)⟩, ⟨47, true, (157721/1000000)⟩, ⟨478, true, (14067/50000)⟩, ⟨36, true, (30543/200000)⟩, ⟨259, true, (305379/1000000)⟩, ⟨249, true, (392401/1000000)⟩, ⟨58, true, (217719/500000)⟩, ⟨359, true, (285891/1000000)⟩, ⟨579, true, (15387/125000)⟩, ⟨168, true, (35551/200000)⟩, ⟨568, true, (78829/500000)⟩, ⟨468, true, (33019/250000)⟩, ⟨789, true, (121239/500000)⟩, ⟨379, true, (188479/1000000)⟩, ⟨236, false, (271573/1000000)⟩, ⟨127, true, (84117/500000)⟩, ⟨17, true, (47193/500000)⟩, ⟨18, true, (39333/125000)⟩, ⟨589, true, (10279/62500)⟩, ⟨349, true, (463649/1000000)⟩, ⟨347, true, (439443/1000000)⟩, ⟨126, true, (33601/100000)⟩, ⟨237, false, (89323/200000)⟩, ⟨269, false, (227373/500000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨235, true, (234099/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 49, 50, 58, 62, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 129, [88, 85, 26], ⟨59, true, (38637/125000)⟩⟩, ⟨.polynomial 45, [9, 86, 31], ⟨89, true, (613793/1000000)⟩⟩, ⟨.polynomial 93, [42, 49, 14], ⟨123, false, (68463/125000)⟩⟩, ⟨.polynomial 94, [35, 44, 75], ⟨239, false, (633319/1000000)⟩⟩, ⟨.polynomial 122, [19, 37, 73], ⟨124, true, (145669/250000)⟩⟩, ⟨.polynomial 95, [85, 84, 34], ⟨248, true, (79519/250000)⟩⟩, ⟨.polynomial 46, [24, 85, 34], ⟨258, true, (392161/1000000)⟩⟩, ⟨.polynomial 96, [46, 86, 34], ⟨128, true, (121353/200000)⟩⟩]
def state58 : List Endpoint := [⟨128, true, (121353/200000)⟩, ⟨258, true, (392161/1000000)⟩, ⟨248, true, (79519/250000)⟩, ⟨124, true, (145669/250000)⟩, ⟨239, false, (633319/1000000)⟩, ⟨123, false, (68463/125000)⟩, ⟨89, true, (613793/1000000)⟩, ⟨59, true, (38637/125000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 97, [55, 0, 74], ⟨278, true, (27453/62500)⟩⟩, ⟨.polynomial 47, [42, 87, 74], ⟨129, true, (177117/500000)⟩⟩, ⟨.polynomial 112, [2, 68, 20], ⟨289, true, (582873/1000000)⟩⟩, ⟨.polynomial 51, [28, 84, 38], ⟨138, true, (421609/1000000)⟩⟩, ⟨.polynomial 52, [81, 32, 78], ⟨148, true, (23367/50000)⟩⟩, ⟨.polynomial 113, [81, 27, 79], ⟨158, true, (451823/1000000)⟩⟩, ⟨.polynomial 53, [1, 66], ⟨489, true, (191371/1000000)⟩⟩, ⟨.polynomial 114, [25, 68], ⟨149, true, (32749/200000)⟩⟩]
def state59 : List Endpoint := [⟨149, true, (32749/200000)⟩, ⟨489, true, (191371/1000000)⟩, ⟨158, true, (451823/1000000)⟩, ⟨148, true, (23367/50000)⟩, ⟨138, true, (421609/1000000)⟩, ⟨289, true, (582873/1000000)⟩, ⟨129, true, (177117/500000)⟩, ⟨278, true, (27453/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 54, [13], ⟨234, false, (68463/125000)⟩⟩, ⟨.polynomial 55, [17], ⟨13, true, (140193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [81, 97, 104, 34, 24, 75], ⟨269, false, (113531/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [82, 98, 105, 35, 32, 13], ⟨468, true, (26837/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [83, 99, 106, 36, 44, 13], ⟨568, true, (6401/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [84, 100, 107, 37, 55, 54, 87], ⟨167, true, (21563/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [85, 101, 108, 38, 57, 14], ⟨168, true, (22271/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [86, 102, 109, 39, 31, 14], ⟨678, true, (138749/1000000)⟩⟩]
def state60 : List Endpoint := [⟨678, true, (138749/1000000)⟩, ⟨168, true, (22271/125000)⟩, ⟨167, true, (21563/200000)⟩, ⟨568, true, (6401/40000)⟩, ⟨468, true, (26837/200000)⟩, ⟨269, false, (113531/250000)⟩, ⟨13, true, (140193/500000)⟩, ⟨234, false, (68463/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [87, 103, 110, 40, 22, 13], ⟨689, true, (231389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [87, 103, 110, 36, 32, 85], ⟨78, false, (200243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [88, 104, 111, 37, 90, 22], ⟨237, false, (441923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [89, 105, 112, 38, 117, 71, 52], ⟨357, true, (327261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [90, 106, 113, 39, 49, 111, 100], ⟨367, true, (105161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [91, 107, 114, 40, 30, 52], ⟨479, true, (16383/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [92, 108, 115, 41, 29, 52], ⟨579, true, (31287/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [93, 109, 116, 42, 29, 20], ⟨789, true, (243721/1000000)⟩⟩]
def state61 : List Endpoint := [⟨789, true, (243721/1000000)⟩, ⟨579, true, (31287/250000)⟩, ⟨479, true, (16383/100000)⟩, ⟨367, true, (105161/1000000)⟩, ⟨357, true, (327261/1000000)⟩, ⟨237, false, (441923/1000000)⟩, ⟨78, false, (200243/500000)⟩, ⟨689, true, (231389/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [93, 105, 118, 53, 34, 108, 19], ⟨146, true, (111549/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [94, 106, 119, 54, 52, 71, 53], ⟨467, true, (123437/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [95, 107, 120, 55, 35, 71, 19], ⟨469, true, (282031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [18, 110, 115, 118, 41, 38, 36], ⟨69, true, (215421/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [94, 101, 114, 69, 29, 22, 72], ⟨578, true, (266049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, true⟩, [93, 4, 54, 112, 20, 34], ⟨236, false, (264301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [83, 4, 9, 113, 20, 40, 72], ⟨16, true, (107253/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [93, 14, 111, 112, 89, 31, 29], ⟨126, true, (336881/1000000)⟩⟩]
def state62 : List Endpoint := [⟨126, true, (336881/1000000)⟩, ⟨16, true, (107253/500000)⟩, ⟨236, false, (264301/1000000)⟩, ⟨578, true, (266049/1000000)⟩, ⟨69, true, (215421/500000)⟩, ⟨469, true, (282031/1000000)⟩, ⟨467, true, (123437/500000)⟩, ⟨146, true, (111549/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨126, true, (336881/1000000)⟩, ⟨16, true, (107253/500000)⟩, ⟨236, false, (264301/1000000)⟩, ⟨578, true, (266049/1000000)⟩, ⟨69, true, (215421/500000)⟩, ⟨469, true, (282031/1000000)⟩, ⟨467, true, (123437/500000)⟩, ⟨789, true, (243721/1000000)⟩, ⟨579, true, (31287/250000)⟩, ⟨479, true, (16383/100000)⟩, ⟨367, true, (105161/1000000)⟩, ⟨357, true, (327261/1000000)⟩, ⟨237, false, (441923/1000000)⟩, ⟨78, false, (200243/500000)⟩, ⟨689, true, (231389/1000000)⟩, ⟨678, true, (138749/1000000)⟩, ⟨168, true, (22271/125000)⟩, ⟨167, true, (21563/200000)⟩, ⟨568, true, (6401/40000)⟩, ⟨468, true, (26837/200000)⟩, ⟨269, false, (113531/250000)⟩, ⟨13, true, (140193/500000)⟩, ⟨149, true, (32749/200000)⟩, ⟨148, true, (23367/50000)⟩, ⟨138, true, (421609/1000000)⟩, ⟨278, true, (27453/62500)⟩, ⟨128, true, (121353/200000)⟩, ⟨124, true, (145669/250000)⟩, ⟨14, true, (345107/1000000)⟩, ⟨39, true, (311/500)⟩, ⟨38, true, (67743/200000)⟩, ⟨34, true, (63609/125000)⟩, ⟨29, true, (386537/1000000)⟩, ⟨28, true, (370077/1000000)⟩, ⟨78, true, (55663/200000)⟩, ⟨269, true, (65323/250000)⟩, ⟨189, true, (89527/200000)⟩, ⟨27, true, (200537/1000000)⟩, ⟨48, true, (187943/500000)⟩, ⟨247, true, (160721/500000)⟩, ⟨26, true, (184077/1000000)⟩, ⟨136, true, (75427/500000)⟩, ⟨256, true, (141503/1000000)⟩, ⟨47, true, (157721/1000000)⟩, ⟨478, true, (14067/50000)⟩, ⟨259, true, (305379/1000000)⟩, ⟨58, true, (217719/500000)⟩, ⟨379, true, (188479/1000000)⟩, ⟨18, true, (39333/125000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 31, 32, 35, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 57, 58, 59, 60, 62, 64, 71, 75, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [59, 72, 44, 75, 28, 48], ⟨17, true, (47287/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [60, 73, 45, 76, 28, 27], ⟨127, true, (341/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [61, 74, 46, 77, 84, 26], ⟨137, true, (39979/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [61, 10, 74, 75, 24, 33, 32], ⟨37, true, (341957/1000000)⟩⟩, ⟨.polynomial 57, [0, 95, 51], ⟨39, true, (155859/250000)⟩⟩, ⟨.polynomial 130, [48, 4, 80], ⟨14, true, (69059/200000)⟩⟩, ⟨.polynomial 58, [49, 97, 15], ⟨49, true, (414551/1000000)⟩⟩, ⟨.polynomial 131, [101, 6, 81], ⟨15, true, (140287/500000)⟩⟩]
def state63 : List Endpoint := [⟨15, true, (140287/500000)⟩, ⟨49, true, (414551/1000000)⟩, ⟨14, true, (69059/200000)⟩, ⟨39, true, (155859/250000)⟩, ⟨37, true, (341957/1000000)⟩, ⟨137, true, (39979/250000)⟩, ⟨127, true, (341/2000)⟩, ⟨17, true, (47287/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 59, [102, 99, 16], ⟨59, true, (77787/250000)⟩⟩, ⟨.polynomial 132, [43, 100, 16], ⟨89, true, (153759/250000)⟩⟩, ⟨.polynomial 123, [49, 8, 85], ⟨124, true, (292471/500000)⟩⟩, ⟨.polynomial 61, [97, 96, 30], ⟨248, true, (64037/200000)⟩⟩, ⟨.polynomial 62, [54, 97, 30], ⟨258, true, (12329/31250)⟩⟩, ⟨.polynomial 63, [13, 98, 29], ⟨128, true, (608049/1000000)⟩⟩, ⟨.polynomial 3, [12, 98, 85], ⟨129, true, (713/2000)⟩⟩, ⟨.polynomial 100, [100, 50, 29], ⟨289, true, (585681/1000000)⟩⟩]
def state64 : List Endpoint := [⟨289, true, (585681/1000000)⟩, ⟨129, true, (713/2000)⟩, ⟨128, true, (608049/1000000)⟩, ⟨258, true, (12329/31250)⟩, ⟨248, true, (64037/200000)⟩, ⟨124, true, (292471/500000)⟩, ⟨89, true, (153759/250000)⟩, ⟨59, true, (77787/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 65, [97, 26, 22], ⟨347, true, (89007/200000)⟩⟩, ⟨.polynomial 66, [98, 95, 22], ⟨349, true, (468031/1000000)⟩⟩, ⟨.polynomial 133, [29, 15, 92], ⟨135, true, (580177/1000000)⟩⟩, ⟨.polynomial 67, [60, 98, 35], ⟨138, true, (211011/500000)⟩⟩, ⟨.polynomial 68, [17, 67, 91], ⟨139, true, (88279/200000)⟩⟩, ⟨.polynomial 69, [31, 100, 36], ⟨378, true, (33691/100000)⟩⟩, ⟨.polynomial 124, [101, 100, 36], ⟨389, true, (417389/1000000)⟩⟩, ⟨.polynomial 71, [97, 26, 95], ⟨158, true, (452049/1000000)⟩⟩]
def state65 : List Endpoint := [⟨158, true, (452049/1000000)⟩, ⟨389, true, (417389/1000000)⟩, ⟨378, true, (33691/100000)⟩, ⟨139, true, (88279/200000)⟩, ⟨138, true, (211011/500000)⟩, ⟨135, true, (580177/1000000)⟩, ⟨349, true, (468031/1000000)⟩, ⟨347, true, (89007/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 101, [57, 17, 56, 62, 90], ⟨24, true, (5813/15625)⟩⟩, ⟨.polynomial 73, [115, 6, 81, 108, 87], ⟨235, true, (234207/1000000)⟩⟩, ⟨.polynomial 74, [116, 5, 82, 8, 88], ⟨239, true, (147121/500000)⟩⟩, ⟨.polynomial 115, [104, 49, 103, 50, 82], ⟨489, true, (959/5000)⟩⟩, ⟨.polynomial 76, [105, 101, 104, 4, 83], ⟨589, true, (41413/250000)⟩⟩, ⟨.polynomial 77, [50, 52, 23, 9, 91], ⟨18, true, (320947/1000000)⟩⟩, ⟨.polynomial 125, [24, 102, 0, 105, 89], ⟨17, true, (47751/500000)⟩⟩, ⟨.polynomial 15, [20, 103, 17, 106, 90], ⟨127, true, (171009/1000000)⟩⟩]
def state66 : List Endpoint := [⟨127, true, (171009/1000000)⟩, ⟨17, true, (47751/500000)⟩, ⟨18, true, (320947/1000000)⟩, ⟨589, true, (41413/250000)⟩, ⟨489, true, (959/5000)⟩, ⟨239, true, (147121/500000)⟩, ⟨235, true, (234207/1000000)⟩, ⟨24, true, (5813/15625)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 80, [28, 116, 123, 81, 89], ⟨379, true, (47243/250000)⟩⟩, ⟨.polynomial 134, [76, 117, 124, 72, 90], ⟨479, true, (82331/500000)⟩⟩, ⟨.polynomial 20, [68, 118, 125, 59, 91], ⟨789, true, (246587/1000000)⟩⟩, ⟨.polynomial 82, [73, 120, 127, 23, 104], ⟨468, true, (134593/1000000)⟩⟩, ⟨.polynomial 21, [82, 121, 128, 23, 105], ⟨568, true, (160483/1000000)⟩⟩, ⟨.polynomial 103, [7, 122, 129, 23, 106], ⟨168, true, (11227/62500)⟩⟩, ⟨.polynomial 135, [130, 22, 28, 123, 107], ⟨689, true, (58043/250000)⟩⟩, ⟨.polynomial 126, [30, 123, 130, 84, 107], ⟨579, true, (62783/500000)⟩⟩]
def state67 : List Endpoint := [⟨579, true, (62783/500000)⟩, ⟨689, true, (58043/250000)⟩, ⟨168, true, (11227/62500)⟩, ⟨568, true, (160483/1000000)⟩, ⟨468, true, (134593/1000000)⟩, ⟨789, true, (246587/1000000)⟩, ⟨479, true, (82331/500000)⟩, ⟨379, true, (47243/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨579, true, (62783/500000)⟩, ⟨689, true, (58043/250000)⟩, ⟨168, true, (11227/62500)⟩, ⟨568, true, (160483/1000000)⟩, ⟨468, true, (134593/1000000)⟩, ⟨789, true, (246587/1000000)⟩, ⟨479, true, (82331/500000)⟩, ⟨379, true, (47243/250000)⟩, ⟨127, true, (171009/1000000)⟩, ⟨17, true, (47751/500000)⟩, ⟨18, true, (320947/1000000)⟩, ⟨589, true, (41413/250000)⟩, ⟨489, true, (959/5000)⟩, ⟨239, true, (147121/500000)⟩, ⟨235, true, (234207/1000000)⟩, ⟨24, true, (5813/15625)⟩, ⟨389, true, (417389/1000000)⟩, ⟨378, true, (33691/100000)⟩, ⟨138, true, (211011/500000)⟩, ⟨135, true, (580177/1000000)⟩, ⟨349, true, (468031/1000000)⟩, ⟨347, true, (89007/200000)⟩, ⟨289, true, (585681/1000000)⟩, ⟨129, true, (713/2000)⟩, ⟨128, true, (608049/1000000)⟩, ⟨258, true, (12329/31250)⟩, ⟨248, true, (64037/200000)⟩, ⟨124, true, (292471/500000)⟩, ⟨59, true, (77787/250000)⟩, ⟨15, true, (140287/500000)⟩, ⟨14, true, (69059/200000)⟩, ⟨39, true, (155859/250000)⟩, ⟨37, true, (341957/1000000)⟩, ⟨126, true, (336881/1000000)⟩, ⟨16, true, (107253/500000)⟩, ⟨236, false, (264301/1000000)⟩, ⟨69, true, (215421/500000)⟩, ⟨469, true, (282031/1000000)⟩, ⟨237, false, (441923/1000000)⟩, ⟨78, false, (200243/500000)⟩, ⟨167, true, (21563/200000)⟩, ⟨269, false, (113531/250000)⟩, ⟨13, true, (140193/500000)⟩, ⟨148, true, (23367/50000)⟩, ⟨278, true, (27453/62500)⟩, ⟨38, true, (67743/200000)⟩, ⟨34, true, (63609/125000)⟩, ⟨29, true, (386537/1000000)⟩, ⟨28, true, (370077/1000000)⟩, ⟨189, true, (89527/200000)⟩, ⟨27, true, (200537/1000000)⟩, ⟨26, true, (184077/1000000)⟩, ⟨136, true, (75427/500000)⟩, ⟨47, true, (157721/1000000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 40, 41, 42, 44, 45, 52, 53, 57, 60, 61, 63, 65, 70, 71, 72, 73, 76, 77, 80, 81, 83, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 127, [31, 11, 28, 16, 70], ⟨359, true, (290371/1000000)⟩⟩, ⟨.polynomial 83, [44, 101, 19, 100, 85, 30, 67], ⟨58, true, (443069/1000000)⟩⟩, ⟨.polynomial 136, [29, 98, 45, 53, 28, 36, 57], ⟨46, true, (33659/125000)⟩⟩, ⟨.polynomial 118, [29, 98, 15, 53, 25, 56, 42], ⟨249, true, (50131/125000)⟩⟩, ⟨.polynomial 119, [29, 99, 15, 54, 26, 102, 43], ⟨259, true, (310569/1000000)⟩⟩, ⟨.polynomial 137, [81, 36, 22, 102, 23, 100, 75], ⟨137, true, (160117/1000000)⟩⟩, ⟨.polynomial 85, [4, 94, 17, 56, 34, 50, 76], ⟨257, true, (4108/15625)⟩⟩, ⟨.polynomial 86, [89, 55, 43, 99, 38, 96, 74], ⟨36, true, (153607/1000000)⟩⟩]
def state68 : List Endpoint := [⟨36, true, (153607/1000000)⟩, ⟨257, true, (4108/15625)⟩, ⟨137, true, (160117/1000000)⟩, ⟨259, true, (310569/1000000)⟩, ⟨249, true, (50131/125000)⟩, ⟨46, true, (33659/125000)⟩, ⟨58, true, (443069/1000000)⟩, ⟨359, true, (290371/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 28, [87, 30, 84, 4, 51, 96, 76], ⟨478, true, (71697/250000)⟩⟩, ⟨.polynomial 29, [108, 3, 66, 51, 107, 95, 74], ⟨47, true, (79037/500000)⟩⟩, ⟨.polynomial 88, [101, 62, 69, 70, 100, 29, 76], ⟨256, true, (35487/250000)⟩⟩, ⟨.polynomial 106, [35, 93, 60, 104, 34, 94, 78], ⟨136, true, (30459/200000)⟩⟩, ⟨.polynomial 31, [101, 43, 108, 25, 60, 94, 76], ⟨26, true, (36991/200000)⟩⟩, ⟨.polynomial 120, [61, 19, 35, 3, 60, 4, 83], ⟨247, true, (329267/1000000)⟩⟩, ⟨.polynomial 89, [57, 7, 38, 71, 40, 92, 83], ⟨578, true, (272031/1000000)⟩⟩, ⟨.polynomial 108, [103, 49, 110, 48, 62, 55, 76], ⟨169, true, (343473/1000000)⟩⟩]
def state69 : List Endpoint := [⟨169, true, (343473/1000000)⟩, ⟨578, true, (272031/1000000)⟩, ⟨247, true, (329267/1000000)⟩, ⟨26, true, (36991/200000)⟩, ⟨136, true, (30459/200000)⟩, ⟨256, true, (35487/250000)⟩, ⟨47, true, (79037/500000)⟩, ⟨478, true, (71697/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 34, [31, 92, 42, 25, 64, 95, 74], ⟨48, true, (76459/200000)⟩⟩, ⟨.polynomial 128, [62, 92, 33, 26, 48, 93, 87], ⟨137, true, (16109/100000)⟩⟩, ⟨.polynomial 35, [106, 28, 113, 42, 65, 94, 80], ⟨27, true, (101263/500000)⟩⟩, ⟨.polynomial 35, [107, 29, 114, 43, 66, 95, 80], ⟨189, true, (113019/250000)⟩⟩, ⟨.polynomial 38, [114, 4, 47, 102, 80, 57, 86], ⟨269, true, (132733/500000)⟩⟩, ⟨.polynomial 109, [67, 97, 51, 38, 63, 12, 87], ⟨78, true, (1769/6250)⟩⟩, ⟨.polynomial 41, [9, 118, 111], ⟨28, true, (74191/200000)⟩⟩, ⟨.polynomial 42, [4, 118, 111], ⟨29, true, (194263/500000)⟩⟩]
def state70 : List Endpoint := [⟨29, true, (194263/500000)⟩, ⟨28, true, (74191/200000)⟩, ⟨78, true, (1769/6250)⟩, ⟨269, true, (132733/500000)⟩, ⟨189, true, (113019/250000)⟩, ⟨27, true, (101263/500000)⟩, ⟨137, true, (16109/100000)⟩, ⟨48, true, (76459/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨29, true, (194263/500000)⟩, ⟨28, true, (74191/200000)⟩, ⟨78, true, (1769/6250)⟩, ⟨269, true, (132733/500000)⟩, ⟨189, true, (113019/250000)⟩, ⟨27, true, (101263/500000)⟩, ⟨137, true, (16109/100000)⟩, ⟨48, true, (76459/200000)⟩, ⟨578, true, (272031/1000000)⟩, ⟨247, true, (329267/1000000)⟩, ⟨26, true, (36991/200000)⟩, ⟨136, true, (30459/200000)⟩, ⟨256, true, (35487/250000)⟩, ⟨47, true, (79037/500000)⟩, ⟨478, true, (71697/250000)⟩, ⟨36, true, (153607/1000000)⟩, ⟨259, true, (310569/1000000)⟩, ⟨249, true, (50131/125000)⟩, ⟨46, true, (33659/125000)⟩, ⟨58, true, (443069/1000000)⟩, ⟨359, true, (290371/1000000)⟩, ⟨579, true, (62783/500000)⟩, ⟨689, true, (58043/250000)⟩, ⟨168, true, (11227/62500)⟩, ⟨568, true, (160483/1000000)⟩, ⟨468, true, (134593/1000000)⟩, ⟨789, true, (246587/1000000)⟩, ⟨479, true, (82331/500000)⟩, ⟨379, true, (47243/250000)⟩, ⟨127, true, (171009/1000000)⟩, ⟨17, true, (47751/500000)⟩, ⟨18, true, (320947/1000000)⟩, ⟨235, true, (234207/1000000)⟩, ⟨349, true, (468031/1000000)⟩, ⟨347, true, (89007/200000)⟩, ⟨37, true, (341957/1000000)⟩, ⟨126, true, (336881/1000000)⟩, ⟨236, false, (264301/1000000)⟩, ⟨237, false, (441923/1000000)⟩, ⟨269, false, (113531/250000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 44, 45, 56, 57, 59, 62, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 110, [15, 18, 71], ⟨34, true, (515879/1000000)⟩⟩, ⟨.polynomial 90, [16, 82, 70], ⟨38, true, (339607/1000000)⟩⟩, ⟨.polynomial 92, [37, 82, 30], ⟨39, true, (623929/1000000)⟩⟩, ⟨.polynomial 43, [16, 33, 68], ⟨14, true, (21661/62500)⟩⟩, ⟨.polynomial 44, [17, 84, 31], ⟨49, true, (51967/125000)⟩⟩, ⟨.polynomial 121, [87, 35, 69], ⟨15, true, (140751/500000)⟩⟩, ⟨.polynomial 129, [88, 86, 27], ⟨59, true, (155783/500000)⟩⟩, ⟨.polynomial 45, [9, 87, 33], ⟨89, true, (622627/1000000)⟩⟩]
def state71 : List Endpoint := [⟨89, true, (622627/1000000)⟩, ⟨59, true, (155783/500000)⟩, ⟨15, true, (140751/500000)⟩, ⟨49, true, (51967/125000)⟩, ⟨14, true, (21661/62500)⟩, ⟨39, true, (623929/1000000)⟩, ⟨38, true, (339607/1000000)⟩, ⟨34, true, (515879/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 93, [46, 52, 14], ⟨123, false, (10827/20000)⟩⟩, ⟨.polynomial 94, [46, 48, 77], ⟨239, false, (25017/40000)⟩⟩, ⟨.polynomial 122, [19, 39, 75], ⟨124, true, (148319/250000)⟩⟩, ⟨.polynomial 95, [86, 85, 36], ⟨248, true, (320593/1000000)⟩⟩, ⟨.polynomial 46, [24, 86, 36], ⟨258, true, (395431/1000000)⟩⟩, ⟨.polynomial 96, [49, 87, 36], ⟨128, true, (609513/1000000)⟩⟩, ⟨.polynomial 97, [58, 0, 76], ⟨278, true, (110499/250000)⟩⟩, ⟨.polynomial 47, [44, 88, 76], ⟨129, true, (357009/1000000)⟩⟩]
def state72 : List Endpoint := [⟨129, true, (357009/1000000)⟩, ⟨278, true, (110499/250000)⟩, ⟨128, true, (609513/1000000)⟩, ⟨258, true, (395431/1000000)⟩, ⟨248, true, (320593/1000000)⟩, ⟨124, true, (148319/250000)⟩, ⟨239, false, (25017/40000)⟩, ⟨123, false, (10827/20000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 48, [90, 19, 38], ⟨289, true, (295319/500000)⟩⟩, ⟨.polynomial 49, [51, 23, 82], ⟨134, true, (5593/8000)⟩⟩, ⟨.polynomial 51, [29, 87, 41], ⟨138, true, (424927/1000000)⟩⟩, ⟨.polynomial 52, [84, 33, 81], ⟨148, true, (118197/250000)⟩⟩, ⟨.polynomial 113, [84, 28, 82], ⟨158, true, (458031/1000000)⟩⟩, ⟨.polynomial 53, [1, 69], ⟨489, true, (96801/500000)⟩⟩, ⟨.polynomial 114, [26, 71], ⟨149, true, (16537/100000)⟩⟩, ⟨.polynomial 54, [14], ⟨234, false, (10827/20000)⟩⟩]
def state73 : List Endpoint := [⟨234, false, (10827/20000)⟩, ⟨149, true, (16537/100000)⟩, ⟨489, true, (96801/500000)⟩, ⟨158, true, (458031/1000000)⟩, ⟨148, true, (118197/250000)⟩, ⟨138, true, (424927/1000000)⟩, ⟨134, true, (5593/8000)⟩, ⟨289, true, (295319/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 55, [18], ⟨13, true, (140751/500000)⟩⟩, ⟨.polynomial 56, [7], ⟨145, false, (2407/8000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [85, 100, 107, 36, 26, 79], ⟨269, false, (453739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [86, 101, 108, 37, 34, 15], ⟨468, true, (135911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [87, 102, 109, 38, 47, 15], ⟨568, true, (162133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [88, 103, 110, 39, 59, 58, 91], ⟨167, true, (108567/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [89, 104, 111, 40, 61, 16], ⟨168, true, (35983/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [90, 105, 112, 41, 33, 16], ⟨678, true, (70097/500000)⟩⟩]
def state74 : List Endpoint := [⟨678, true, (70097/500000)⟩, ⟨168, true, (35983/200000)⟩, ⟨167, true, (108567/1000000)⟩, ⟨568, true, (162133/1000000)⟩, ⟨468, true, (135911/1000000)⟩, ⟨269, false, (453739/1000000)⟩, ⟨145, false, (2407/8000)⟩, ⟨13, true, (140751/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [91, 106, 113, 42, 24, 15], ⟨689, true, (117299/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [91, 106, 113, 38, 34, 89], ⟨78, false, (100077/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [92, 107, 114, 39, 94, 24], ⟨237, false, (87449/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [93, 108, 115, 40, 119, 67, 55], ⟨357, true, (41189/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [94, 109, 116, 41, 51, 114, 104], ⟨367, true, (105343/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [95, 110, 117, 42, 32, 54], ⟨479, true, (10397/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [96, 111, 118, 43, 31, 54], ⟨579, true, (31677/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [97, 112, 119, 44, 31, 22], ⟨789, true, (123551/500000)⟩⟩]
def state75 : List Endpoint := [⟨789, true, (123551/500000)⟩, ⟨579, true, (31677/250000)⟩, ⟨479, true, (10397/62500)⟩, ⟨367, true, (105343/1000000)⟩, ⟨357, true, (41189/125000)⟩, ⟨237, false, (87449/200000)⟩, ⟨78, false, (100077/250000)⟩, ⟨689, true, (117299/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [97, 109, 121, 55, 36, 22, 20], ⟨146, true, (224881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [98, 110, 122, 56, 54, 75, 55], ⟨467, true, (249957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [99, 111, 123, 57, 37, 75, 20], ⟨469, true, (142467/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [19, 114, 118, 121, 43, 40, 38], ⟨69, true, (433641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, true⟩, [96, 3, 55, 115, 20, 35], ⟨236, false, (64749/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [87, 3, 8, 116, 20, 41, 75], ⟨16, true, (216713/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [96, 13, 114, 115, 92, 32, 30], ⟨126, true, (168837/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [96, 109, 61, 112, 43, 78], ⟨17, true, (47843/500000)⟩⟩]
def state76 : List Endpoint := [⟨17, true, (47843/500000)⟩, ⟨126, true, (168837/500000)⟩, ⟨16, true, (216713/1000000)⟩, ⟨236, false, (64749/250000)⟩, ⟨69, true, (433641/1000000)⟩, ⟨469, true, (142467/500000)⟩, ⟨467, true, (249957/1000000)⟩, ⟨146, true, (224881/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨17, true, (47843/500000)⟩, ⟨126, true, (168837/500000)⟩, ⟨16, true, (216713/1000000)⟩, ⟨236, false, (64749/250000)⟩, ⟨69, true, (433641/1000000)⟩, ⟨469, true, (142467/500000)⟩, ⟨467, true, (249957/1000000)⟩, ⟨789, true, (123551/500000)⟩, ⟨579, true, (31677/250000)⟩, ⟨479, true, (10397/62500)⟩, ⟨367, true, (105343/1000000)⟩, ⟨357, true, (41189/125000)⟩, ⟨237, false, (87449/200000)⟩, ⟨78, false, (100077/250000)⟩, ⟨689, true, (117299/500000)⟩, ⟨678, true, (70097/500000)⟩, ⟨168, true, (35983/200000)⟩, ⟨167, true, (108567/1000000)⟩, ⟨568, true, (162133/1000000)⟩, ⟨468, true, (135911/1000000)⟩, ⟨269, false, (453739/1000000)⟩, ⟨145, false, (2407/8000)⟩, ⟨13, true, (140751/500000)⟩, ⟨149, true, (16537/100000)⟩, ⟨158, true, (458031/1000000)⟩, ⟨148, true, (118197/250000)⟩, ⟨138, true, (424927/1000000)⟩, ⟨134, true, (5593/8000)⟩, ⟨278, true, (110499/250000)⟩, ⟨128, true, (609513/1000000)⟩, ⟨124, true, (148319/250000)⟩, ⟨39, true, (623929/1000000)⟩, ⟨38, true, (339607/1000000)⟩, ⟨34, true, (515879/1000000)⟩, ⟨29, true, (194263/500000)⟩, ⟨28, true, (74191/200000)⟩, ⟨78, true, (1769/6250)⟩, ⟨269, true, (132733/500000)⟩, ⟨189, true, (113019/250000)⟩, ⟨27, true, (101263/500000)⟩, ⟨48, true, (76459/200000)⟩, ⟨247, true, (329267/1000000)⟩, ⟨26, true, (36991/200000)⟩, ⟨136, true, (30459/200000)⟩, ⟨256, true, (35487/250000)⟩, ⟨47, true, (79037/500000)⟩, ⟨478, true, (71697/250000)⟩, ⟨259, true, (310569/1000000)⟩, ⟨58, true, (443069/1000000)⟩, ⟨379, true, (47243/250000)⟩, ⟨347, true, (89007/200000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (28739/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 33, 34, 37, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 64, 67, 76, 82, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [60, 73, 46, 76, 30, 29], ⟨127, true, (172413/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [61, 74, 47, 77, 28, 27], ⟨137, true, (161127/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [61, 9, 74, 75, 24, 34, 33], ⟨37, true, (85791/250000)⟩⟩, ⟨.polynomial 57, [0, 94, 52], ⟨39, true, (39071/62500)⟩⟩, ⟨.polynomial 130, [49, 4, 80], ⟨14, true, (8669/25000)⟩⟩, ⟨.polynomial 58, [50, 96, 14], ⟨49, true, (208713/500000)⟩⟩, ⟨.polynomial 131, [99, 6, 81], ⟨15, true, (140843/500000)⟩⟩, ⟨.polynomial 59, [100, 98, 15], ⟨59, true, (78177/250000)⟩⟩]
def state77 : List Endpoint := [⟨59, true, (78177/250000)⟩, ⟨15, true, (140843/500000)⟩, ⟨49, true, (208713/500000)⟩, ⟨14, true, (8669/25000)⟩, ⟨39, true, (39071/62500)⟩, ⟨37, true, (85791/250000)⟩, ⟨137, true, (161127/1000000)⟩, ⟨127, true, (172413/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 132, [44, 99, 15], ⟨89, true, (311571/500000)⟩⟩, ⟨.polynomial 123, [50, 8, 85], ⟨124, true, (14867/25000)⟩⟩, ⟨.polynomial 61, [96, 95, 29], ⟨248, true, (321911/1000000)⟩⟩, ⟨.polynomial 62, [55, 96, 29], ⟨258, true, (397081/1000000)⟩⟩, ⟨.polynomial 63, [13, 97, 28], ⟨128, true, (610589/1000000)⟩⟩, ⟨.polynomial 3, [12, 97, 85], ⟨129, true, (358413/1000000)⟩⟩, ⟨.polynomial 100, [99, 51, 28], ⟨289, true, (74133/125000)⟩⟩, ⟨.polynomial 138, [65, 13, 91], ⟨134, true, (349581/500000)⟩⟩]
def state78 : List Endpoint := [⟨134, true, (349581/500000)⟩, ⟨289, true, (74133/125000)⟩, ⟨129, true, (358413/1000000)⟩, ⟨128, true, (610589/1000000)⟩, ⟨258, true, (397081/1000000)⟩, ⟨248, true, (321911/1000000)⟩, ⟨124, true, (14867/25000)⟩, ⟨89, true, (311571/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 65, [98, 26, 22], ⟨347, true, (4483/10000)⟩⟩, ⟨.polynomial 66, [99, 96, 22], ⟨349, true, (235467/500000)⟩⟩, ⟨.polynomial 133, [29, 16, 93], ⟨135, true, (583639/1000000)⟩⟩, ⟨.polynomial 67, [62, 99, 35], ⟨138, true, (42521/100000)⟩⟩, ⟨.polynomial 68, [18, 69, 92], ⟨139, true, (443099/1000000)⟩⟩, ⟨.polynomial 69, [31, 101, 36], ⟨378, true, (338537/1000000)⟩⟩, ⟨.polynomial 124, [102, 101, 36], ⟨389, true, (210299/500000)⟩⟩, ⟨.polynomial 101, [58, 17, 57, 63, 90], ⟨24, true, (188923/500000)⟩⟩]
def state79 : List Endpoint := [⟨24, true, (188923/500000)⟩, ⟨389, true, (210299/500000)⟩, ⟨378, true, (338537/1000000)⟩, ⟨139, true, (443099/1000000)⟩, ⟨138, true, (42521/100000)⟩, ⟨135, true, (583639/1000000)⟩, ⟨349, true, (235467/500000)⟩, ⟨347, true, (4483/10000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 73, [114, 5, 81, 107, 87], ⟨235, true, (235327/1000000)⟩⟩, ⟨.polynomial 74, [115, 4, 82, 7, 88], ⟨239, true, (295733/1000000)⟩⟩, ⟨.polynomial 115, [104, 49, 103, 51, 47], ⟨489, true, (197253/1000000)⟩⟩, ⟨.polynomial 76, [105, 101, 104, 51, 48], ⟨589, true, (85161/500000)⟩⟩, ⟨.polynomial 77, [50, 53, 23, 8, 91], ⟨18, true, (325329/1000000)⟩⟩, ⟨.polynomial 125, [24, 102, 0, 105, 89], ⟨17, true, (4817/50000)⟩⟩, ⟨.polynomial 15, [20, 103, 17, 106, 90], ⟨127, true, (172769/1000000)⟩⟩, ⟨.polynomial 80, [28, 115, 122, 82, 89], ⟨379, true, (189387/1000000)⟩⟩]
def state80 : List Endpoint := [⟨379, true, (189387/1000000)⟩, ⟨127, true, (172769/1000000)⟩, ⟨17, true, (4817/50000)⟩, ⟨18, true, (325329/1000000)⟩, ⟨589, true, (85161/500000)⟩, ⟨489, true, (197253/1000000)⟩, ⟨239, true, (295733/1000000)⟩, ⟨235, true, (235327/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 134, [77, 116, 123, 73, 90], ⟨479, true, (10467/62500)⟩⟩, ⟨.polynomial 20, [69, 117, 124, 61, 91], ⟨789, true, (49831/200000)⟩⟩, ⟨.polynomial 139, [31, 107, 4, 12, 47], ⟨137, true, (80599/500000)⟩⟩, ⟨.polynomial 82, [75, 120, 127, 24, 105], ⟨468, true, (68083/500000)⟩⟩, ⟨.polynomial 21, [84, 121, 128, 24, 106], ⟨568, true, (40613/250000)⟩⟩, ⟨.polynomial 103, [8, 122, 129, 24, 107], ⟨168, true, (18097/100000)⟩⟩, ⟨.polynomial 135, [130, 23, 29, 123, 108], ⟨689, true, (235167/1000000)⟩⟩, ⟨.polynomial 126, [31, 123, 130, 86, 108], ⟨579, true, (126941/1000000)⟩⟩]
def state81 : List Endpoint := [⟨579, true, (126941/1000000)⟩, ⟨689, true, (235167/1000000)⟩, ⟨168, true, (18097/100000)⟩, ⟨568, true, (40613/250000)⟩, ⟨468, true, (68083/500000)⟩, ⟨137, true, (80599/500000)⟩, ⟨789, true, (49831/200000)⟩, ⟨479, true, (10467/62500)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨579, true, (126941/1000000)⟩, ⟨689, true, (235167/1000000)⟩, ⟨168, true, (18097/100000)⟩, ⟨568, true, (40613/250000)⟩, ⟨468, true, (68083/500000)⟩, ⟨137, true, (80599/500000)⟩, ⟨789, true, (49831/200000)⟩, ⟨479, true, (10467/62500)⟩, ⟨379, true, (189387/1000000)⟩, ⟨127, true, (172769/1000000)⟩, ⟨17, true, (4817/50000)⟩, ⟨18, true, (325329/1000000)⟩, ⟨589, true, (85161/500000)⟩, ⟨489, true, (197253/1000000)⟩, ⟨239, true, (295733/1000000)⟩, ⟨235, true, (235327/1000000)⟩, ⟨24, true, (188923/500000)⟩, ⟨389, true, (210299/500000)⟩, ⟨378, true, (338537/1000000)⟩, ⟨138, true, (42521/100000)⟩, ⟨135, true, (583639/1000000)⟩, ⟨349, true, (235467/500000)⟩, ⟨347, true, (4483/10000)⟩, ⟨134, true, (349581/500000)⟩, ⟨289, true, (74133/125000)⟩, ⟨129, true, (358413/1000000)⟩, ⟨128, true, (610589/1000000)⟩, ⟨258, true, (397081/1000000)⟩, ⟨248, true, (321911/1000000)⟩, ⟨124, true, (14867/25000)⟩, ⟨59, true, (78177/250000)⟩, ⟨15, true, (140843/500000)⟩, ⟨14, true, (8669/25000)⟩, ⟨39, true, (39071/62500)⟩, ⟨37, true, (85791/250000)⟩, ⟨126, true, (168837/500000)⟩, ⟨16, true, (216713/1000000)⟩, ⟨236, false, (64749/250000)⟩, ⟨69, true, (433641/1000000)⟩, ⟨469, true, (142467/500000)⟩, ⟨237, false, (87449/200000)⟩, ⟨78, false, (100077/250000)⟩, ⟨167, true, (108567/1000000)⟩, ⟨269, false, (453739/1000000)⟩, ⟨13, true, (140751/500000)⟩, ⟨148, true, (118197/250000)⟩, ⟨278, true, (110499/250000)⟩, ⟨38, true, (339607/1000000)⟩, ⟨34, true, (515879/1000000)⟩, ⟨29, true, (194263/500000)⟩, ⟨28, true, (74191/200000)⟩, ⟨189, true, (113019/250000)⟩, ⟨27, true, (101263/500000)⟩, ⟨26, true, (36991/200000)⟩, ⟨136, true, (30459/200000)⟩, ⟨47, true, (79037/500000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 41, 42, 43, 44, 45, 52, 53, 57, 60, 62, 65, 68, 72, 73, 74, 75, 78, 79, 82, 83, 85, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 127, [33, 12, 30, 17, 72], ⟨359, true, (296419/1000000)⟩⟩, ⟨.polynomial 83, [46, 100, 20, 99, 87, 32, 69], ⟨58, true, (447597/1000000)⟩⟩, ⟨.polynomial 136, [31, 98, 47, 55, 30, 38, 59], ⟨46, true, (34207/125000)⟩⟩, ⟨.polynomial 118, [31, 98, 16, 55, 27, 58, 44], ⟨249, true, (408771/1000000)⟩⟩, ⟨.polynomial 119, [31, 99, 16, 56, 28, 101, 45], ⟨259, true, (316201/1000000)⟩⟩, ⟨.polynomial 85, [3, 93, 17, 57, 35, 51, 77], ⟨257, true, (266949/1000000)⟩⟩, ⟨.polynomial 86, [90, 56, 44, 98, 39, 95, 75], ⟨36, true, (154187/1000000)⟩⟩, ⟨.polynomial 28, [88, 31, 85, 3, 52, 95, 77], ⟨478, true, (145421/500000)⟩⟩]
def state82 : List Endpoint := [⟨478, true, (145421/500000)⟩, ⟨36, true, (154187/1000000)⟩, ⟨257, true, (266949/1000000)⟩, ⟨259, true, (316201/1000000)⟩, ⟨249, true, (408771/1000000)⟩, ⟨46, true, (34207/125000)⟩, ⟨58, true, (447597/1000000)⟩, ⟨359, true, (296419/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 29, [106, 13, 67, 52, 105, 31, 75], ⟨47, true, (39767/250000)⟩⟩, ⟨.polynomial 88, [100, 63, 70, 71, 99, 29, 77], ⟨256, true, (142661/1000000)⟩⟩, ⟨.polynomial 106, [36, 94, 61, 103, 35, 95, 79], ⟨136, true, (76627/500000)⟩⟩, ⟨.polynomial 31, [100, 44, 107, 25, 61, 95, 77], ⟨26, true, (185539/1000000)⟩⟩, ⟨.polynomial 120, [62, 19, 36, 3, 61, 4, 84], ⟨247, true, (67121/200000)⟩⟩, ⟨.polynomial 89, [58, 7, 39, 72, 41, 93, 84], ⟨578, true, (17279/62500)⟩⟩, ⟨.polynomial 108, [102, 50, 109, 49, 63, 56, 77], ⟨169, true, (43297/125000)⟩⟩, ⟨.polynomial 34, [31, 93, 43, 25, 65, 96, 75], ⟨48, true, (24147/62500)⟩⟩]
def state83 : List Endpoint := [⟨48, true, (24147/62500)⟩, ⟨169, true, (43297/125000)⟩, ⟨578, true, (17279/62500)⟩, ⟨247, true, (67121/200000)⟩, ⟨26, true, (185539/1000000)⟩, ⟨136, true, (76627/500000)⟩, ⟨256, true, (142661/1000000)⟩, ⟨47, true, (39767/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 128, [63, 93, 33, 26, 49, 94, 88], ⟨137, true, (162211/1000000)⟩⟩, ⟨.polynomial 35, [105, 28, 112, 43, 66, 95, 81], ⟨27, true, (101949/500000)⟩⟩, ⟨.polynomial 35, [106, 29, 113, 44, 67, 96, 81], ⟨189, true, (227569/500000)⟩⟩, ⟨.polynomial 38, [113, 4, 48, 103, 81, 58, 87], ⟨269, true, (134197/500000)⟩⟩, ⟨.polynomial 109, [68, 98, 52, 38, 64, 12, 88], ⟨78, true, (286717/1000000)⟩⟩, ⟨.polynomial 41, [9, 117, 110], ⟨28, true, (371539/1000000)⟩⟩, ⟨.polynomial 42, [4, 117, 110], ⟨29, true, (194949/500000)⟩⟩, ⟨.polynomial 110, [16, 20, 110], ⟨34, true, (520843/1000000)⟩⟩]
def state84 : List Endpoint := [⟨34, true, (520843/1000000)⟩, ⟨29, true, (194949/500000)⟩, ⟨28, true, (371539/1000000)⟩, ⟨78, true, (286717/1000000)⟩, ⟨269, true, (134197/500000)⟩, ⟨189, true, (227569/500000)⟩, ⟨27, true, (101949/500000)⟩, ⟨137, true, (162211/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨34, true, (520843/1000000)⟩, ⟨29, true, (194949/500000)⟩, ⟨28, true, (371539/1000000)⟩, ⟨78, true, (286717/1000000)⟩, ⟨269, true, (134197/500000)⟩, ⟨189, true, (227569/500000)⟩, ⟨27, true, (101949/500000)⟩, ⟨137, true, (162211/1000000)⟩, ⟨48, true, (24147/62500)⟩, ⟨578, true, (17279/62500)⟩, ⟨247, true, (67121/200000)⟩, ⟨26, true, (185539/1000000)⟩, ⟨136, true, (76627/500000)⟩, ⟨256, true, (142661/1000000)⟩, ⟨47, true, (39767/250000)⟩, ⟨478, true, (145421/500000)⟩, ⟨36, true, (154187/1000000)⟩, ⟨259, true, (316201/1000000)⟩, ⟨249, true, (408771/1000000)⟩, ⟨58, true, (447597/1000000)⟩, ⟨359, true, (296419/1000000)⟩, ⟨579, true, (126941/1000000)⟩, ⟨689, true, (235167/1000000)⟩, ⟨168, true, (18097/100000)⟩, ⟨568, true, (40613/250000)⟩, ⟨468, true, (68083/500000)⟩, ⟨789, true, (49831/200000)⟩, ⟨479, true, (10467/62500)⟩, ⟨379, true, (189387/1000000)⟩, ⟨127, true, (172769/1000000)⟩, ⟨17, true, (4817/50000)⟩, ⟨18, true, (325329/1000000)⟩, ⟨489, true, (197253/1000000)⟩, ⟨235, true, (235327/1000000)⟩, ⟨349, true, (235467/500000)⟩, ⟨347, true, (4483/10000)⟩, ⟨37, true, (85791/250000)⟩, ⟨126, true, (168837/500000)⟩, ⟨236, false, (64749/250000)⟩, ⟨237, false, (87449/200000)⟩, ⟨269, false, (453739/1000000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 37, 39, 45, 46, 58, 59, 61, 64, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 90, [16, 81, 70], ⟨38, true, (340187/1000000)⟩⟩, ⟨.polynomial 92, [37, 81, 29], ⟨39, true, (625551/1000000)⟩⟩, ⟨.polynomial 43, [16, 32, 68], ⟨14, true, (43551/125000)⟩⟩, ⟨.polynomial 44, [17, 83, 30], ⟨49, true, (20977/50000)⟩⟩, ⟨.polynomial 121, [86, 34, 69], ⟨15, true, (14117/50000)⟩⟩, ⟨.polynomial 129, [87, 85, 26], ⟨59, true, (312941/1000000)⟩⟩, ⟨.polynomial 45, [9, 86, 32], ⟨89, true, (78609/125000)⟩⟩, ⟨.polynomial 93, [46, 52, 14], ⟨123, false, (535551/1000000)⟩⟩]
def state85 : List Endpoint := [⟨123, false, (535551/1000000)⟩, ⟨89, true, (78609/125000)⟩, ⟨59, true, (312941/1000000)⟩, ⟨15, true, (14117/50000)⟩, ⟨49, true, (20977/50000)⟩, ⟨14, true, (43551/125000)⟩, ⟨39, true, (625551/1000000)⟩, ⟨38, true, (340187/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 94, [46, 48, 77], ⟨239, false, (123947/200000)⟩⟩, ⟨.polynomial 122, [19, 38, 75], ⟨124, true, (300687/500000)⟩⟩, ⟨.polynomial 95, [85, 84, 35], ⟨248, true, (161083/500000)⟩⟩, ⟨.polynomial 46, [24, 85, 35], ⟨258, true, (398113/1000000)⟩⟩, ⟨.polynomial 96, [49, 86, 35], ⟨128, true, (152911/250000)⟩⟩, ⟨.polynomial 97, [58, 0, 76], ⟨278, true, (444127/1000000)⟩⟩, ⟨.polynomial 47, [43, 87, 76], ⟨129, true, (358769/1000000)⟩⟩, ⟨.polynomial 48, [89, 19, 37], ⟨289, true, (596561/1000000)⟩⟩]
def state86 : List Endpoint := [⟨289, true, (596561/1000000)⟩, ⟨129, true, (358769/1000000)⟩, ⟨278, true, (444127/1000000)⟩, ⟨128, true, (152911/250000)⟩, ⟨258, true, (398113/1000000)⟩, ⟨248, true, (161083/500000)⟩, ⟨124, true, (300687/500000)⟩, ⟨239, false, (123947/200000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 49, [51, 23, 82], ⟨134, true, (703511/1000000)⟩⟩, ⟨.polynomial 140, [24, 45, 79], ⟨139, true, (222299/500000)⟩⟩, ⟨.polynomial 52, [84, 33, 81], ⟨148, true, (238421/500000)⟩⟩, ⟨.polynomial 113, [84, 28, 82], ⟨158, true, (7226/15625)⟩⟩, ⟨.polynomial 114, [25, 70], ⟨149, true, (16649/100000)⟩⟩, ⟨.polynomial 54, [13], ⟨234, false, (535551/1000000)⟩⟩, ⟨.polynomial 55, [17], ⟨13, true, (14117/50000)⟩⟩, ⟨.polynomial 56, [6], ⟨145, false, (296489/1000000)⟩⟩]
def state87 : List Endpoint := [⟨145, false, (296489/1000000)⟩, ⟨13, true, (14117/50000)⟩, ⟨234, false, (535551/1000000)⟩, ⟨149, true, (16649/100000)⟩, ⟨158, true, (7226/15625)⟩, ⟨148, true, (238421/500000)⟩, ⟨139, true, (222299/500000)⟩, ⟨134, true, (703511/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [84, 98, 105, 35, 25, 78], ⟨269, false, (226737/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [85, 99, 106, 36, 33, 14], ⟨468, true, (137/1000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [86, 100, 107, 37, 45, 14], ⟨568, true, (163527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [87, 101, 108, 38, 57, 56, 90], ⟨167, true, (10907/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [88, 102, 109, 39, 59, 15], ⟨168, true, (90587/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [89, 103, 110, 40, 32, 15], ⟨678, true, (141317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [90, 104, 111, 41, 23, 14], ⟨689, true, (236951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [90, 104, 111, 37, 33, 88], ⟨78, false, (400189/1000000)⟩⟩]
def state88 : List Endpoint := [⟨78, false, (400189/1000000)⟩, ⟨689, true, (236951/1000000)⟩, ⟨678, true, (141317/1000000)⟩, ⟨168, true, (90587/500000)⟩, ⟨167, true, (10907/100000)⟩, ⟨568, true, (163527/1000000)⟩, ⟨468, true, (137/1000)⟩, ⟨269, false, (226737/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [91, 105, 112, 38, 93, 23], ⟨237, false, (433873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [92, 106, 113, 39, 117, 66, 53], ⟨357, true, (332773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [93, 107, 114, 40, 50, 112, 103], ⟨367, true, (105461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [94, 108, 115, 41, 31, 53], ⟨479, true, (168699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [95, 109, 116, 42, 30, 53], ⟨579, true, (25627/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [96, 110, 117, 43, 30, 21], ⟨789, true, (12479/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [96, 108, 119, 54, 35, 21, 19], ⟨146, true, (226443/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [97, 109, 120, 55, 53, 74, 54], ⟨467, true, (252449/1000000)⟩⟩]
def state89 : List Endpoint := [⟨467, true, (252449/1000000)⟩, ⟨146, true, (226443/500000)⟩, ⟨789, true, (12479/50000)⟩, ⟨579, true, (25627/200000)⟩, ⟨479, true, (168699/1000000)⟩, ⟨367, true, (105461/1000000)⟩, ⟨357, true, (332773/1000000)⟩, ⟨237, false, (433873/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [98, 110, 121, 56, 36, 74, 72], ⟨469, true, (72119/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [19, 113, 116, 119, 42, 39, 37], ⟨69, true, (435967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, true⟩, [95, 3, 54, 114, 20, 34], ⟨236, false, (254281/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [86, 3, 8, 115, 20, 40, 73], ⟨16, true, (13659/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [95, 13, 113, 114, 91, 31, 29], ⟨126, true, (338233/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [95, 108, 60, 111, 42, 76], ⟨17, true, (1509/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [96, 109, 61, 112, 36, 33], ⟨127, true, (4347/25000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [96, 9, 109, 110, 24, 46, 45], ⟨37, true, (344083/1000000)⟩⟩]
def state90 : List Endpoint := [⟨37, true, (344083/1000000)⟩, ⟨127, true, (4347/25000)⟩, ⟨17, true, (1509/15625)⟩, ⟨126, true, (338233/1000000)⟩, ⟨16, true, (13659/62500)⟩, ⟨236, false, (254281/1000000)⟩, ⟨69, true, (435967/1000000)⟩, ⟨469, true, (72119/250000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨37, true, (344083/1000000)⟩, ⟨127, true, (4347/25000)⟩, ⟨17, true, (1509/15625)⟩, ⟨126, true, (338233/1000000)⟩, ⟨16, true, (13659/62500)⟩, ⟨236, false, (254281/1000000)⟩, ⟨69, true, (435967/1000000)⟩, ⟨469, true, (72119/250000)⟩, ⟨467, true, (252449/1000000)⟩, ⟨789, true, (12479/50000)⟩, ⟨579, true, (25627/200000)⟩, ⟨479, true, (168699/1000000)⟩, ⟨367, true, (105461/1000000)⟩, ⟨357, true, (332773/1000000)⟩, ⟨237, false, (433873/1000000)⟩, ⟨78, false, (400189/1000000)⟩, ⟨689, true, (236951/1000000)⟩, ⟨678, true, (141317/1000000)⟩, ⟨168, true, (90587/500000)⟩, ⟨167, true, (10907/100000)⟩, ⟨568, true, (163527/1000000)⟩, ⟨468, true, (137/1000)⟩, ⟨269, false, (226737/500000)⟩, ⟨145, false, (296489/1000000)⟩, ⟨13, true, (14117/50000)⟩, ⟨149, true, (16649/100000)⟩, ⟨158, true, (7226/15625)⟩, ⟨148, true, (238421/500000)⟩, ⟨139, true, (222299/500000)⟩, ⟨134, true, (703511/1000000)⟩, ⟨278, true, (444127/1000000)⟩, ⟨38, true, (340187/1000000)⟩, ⟨34, true, (520843/1000000)⟩, ⟨29, true, (194949/500000)⟩, ⟨28, true, (371539/1000000)⟩, ⟨78, true, (286717/1000000)⟩, ⟨269, true, (134197/500000)⟩, ⟨189, true, (227569/500000)⟩, ⟨27, true, (101949/500000)⟩, ⟨137, true, (162211/1000000)⟩, ⟨48, true, (24147/62500)⟩, ⟨247, true, (67121/200000)⟩, ⟨26, true, (185539/1000000)⟩, ⟨136, true, (76627/500000)⟩, ⟨256, true, (142661/1000000)⟩, ⟨47, true, (39767/250000)⟩, ⟨259, true, (316201/1000000)⟩, ⟨58, true, (447597/1000000)⟩, ⟨379, true, (189387/1000000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩, ⟨35, true, (115969/200000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 34, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 65, 67, 76, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 57, [0, 88, 48], ⟨39, true, (62647/100000)⟩⟩, ⟨.polynomial 130, [46, 3, 75], ⟨14, true, (87161/250000)⟩⟩, ⟨.polynomial 58, [47, 90, 13], ⟨49, true, (420767/1000000)⟩⟩, ⟨.polynomial 131, [93, 5, 76], ⟨15, true, (17661/62500)⟩⟩, ⟨.polynomial 59, [94, 92, 14], ⟨59, true, (62827/200000)⟩⟩, ⟨.polynomial 132, [40, 93, 14], ⟨89, true, (629297/1000000)⟩⟩, ⟨.polynomial 123, [47, 7, 80], ⟨124, true, (120497/200000)⟩⟩, ⟨.polynomial 61, [90, 89, 28], ⟨248, true, (323/1000)⟩⟩]
def state91 : List Endpoint := [⟨248, true, (323/1000)⟩, ⟨124, true, (120497/200000)⟩, ⟨89, true, (629297/1000000)⟩, ⟨59, true, (62827/200000)⟩, ⟨15, true, (17661/62500)⟩, ⟨49, true, (420767/1000000)⟩, ⟨14, true, (87161/250000)⟩, ⟨39, true, (62647/100000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 62, [52, 90, 28], ⟨258, true, (99797/250000)⟩⟩, ⟨.polynomial 63, [12, 91, 27], ⟨128, true, (612407/1000000)⟩⟩, ⟨.polynomial 3, [11, 91, 80], ⟨129, true, (8997/25000)⟩⟩, ⟨.polynomial 100, [93, 47, 27], ⟨289, true, (119669/200000)⟩⟩, ⟨.polynomial 65, [92, 24, 20], ⟨347, true, (45091/100000)⟩⟩, ⟨.polynomial 66, [93, 90, 20], ⟨349, true, (118619/250000)⟩⟩, ⟨.polynomial 133, [27, 53, 87], ⟨135, true, (36749/62500)⟩⟩, ⟨.polynomial 67, [58, 93, 33], ⟨138, true, (106857/250000)⟩⟩]
def state92 : List Endpoint := [⟨138, true, (106857/250000)⟩, ⟨135, true, (36749/62500)⟩, ⟨349, true, (118619/250000)⟩, ⟨347, true, (45091/100000)⟩, ⟨289, true, (119669/200000)⟩, ⟨129, true, (8997/25000)⟩, ⟨128, true, (612407/1000000)⟩, ⟨258, true, (99797/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 69, [28, 94, 33], ⟨378, true, (169889/500000)⟩⟩, ⟨.polynomial 124, [95, 94, 33], ⟨389, true, (422951/1000000)⟩⟩, ⟨.polynomial 101, [52, 15, 51, 58, 83], ⟨24, true, (382319/1000000)⟩⟩, ⟨.polynomial 74, [106, 47, 74, 5, 80], ⟨239, true, (74341/250000)⟩⟩, ⟨.polynomial 115, [96, 45, 95, 47, 43], ⟨489, true, (100897/500000)⟩⟩, ⟨.polynomial 76, [97, 93, 96, 47, 44], ⟨589, true, (21779/125000)⟩⟩, ⟨.polynomial 77, [46, 49, 20, 6, 83], ⟨18, true, (164471/500000)⟩⟩, ⟨.polynomial 125, [21, 94, 0, 97, 81], ⟨17, true, (12141/125000)⟩⟩]
def state93 : List Endpoint := [⟨17, true, (12141/125000)⟩, ⟨18, true, (164471/500000)⟩, ⟨589, true, (21779/125000)⟩, ⟨489, true, (100897/500000)⟩, ⟨239, true, (74341/250000)⟩, ⟨24, true, (382319/1000000)⟩, ⟨389, true, (422951/1000000)⟩, ⟨378, true, (169889/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 15, [17, 95, 14, 98, 82], ⟨127, true, (43537/250000)⟩⟩, ⟨.polynomial 80, [25, 106, 113, 74, 81], ⟨379, true, (189703/1000000)⟩⟩, ⟨.polynomial 134, [71, 107, 114, 67, 82], ⟨479, true, (169991/1000000)⟩⟩, ⟨.polynomial 141, [3, 108, 115, 2, 83], ⟨179, true, (46611/500000)⟩⟩, ⟨.polynomial 20, [63, 109, 116, 58, 84], ⟨789, true, (5023/20000)⟩⟩, ⟨.polynomial 139, [29, 100, 5, 12, 44], ⟨137, true, (162427/1000000)⟩⟩, ⟨.polynomial 82, [70, 112, 119, 22, 98], ⟨468, true, (137161/1000000)⟩⟩, ⟨.polynomial 21, [78, 113, 120, 22, 99], ⟨568, true, (32747/200000)⟩⟩]
def state94 : List Endpoint := [⟨568, true, (32747/200000)⟩, ⟨468, true, (137161/1000000)⟩, ⟨137, true, (162427/1000000)⟩, ⟨789, true, (5023/20000)⟩, ⟨179, true, (46611/500000)⟩, ⟨479, true, (169991/1000000)⟩, ⟨379, true, (189703/1000000)⟩, ⟨127, true, (43537/250000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 103, [9, 114, 121, 22, 100], ⟨168, true, (9101/50000)⟩⟩, ⟨.polynomial 135, [122, 21, 27, 115, 101], ⟨689, true, (118689/500000)⟩⟩, ⟨.polynomial 126, [29, 115, 122, 80, 101], ⟨579, true, (64189/500000)⟩⟩, ⟨.polynomial 83, [62, 127, 19, 126, 114, 31, 96], ⟨58, true, (450937/1000000)⟩⟩, ⟨.polynomial 136, [29, 125, 63, 78, 28, 40, 86], ⟨46, true, (13849/50000)⟩⟩, ⟨.polynomial 118, [29, 125, 16, 75, 25, 82, 52], ⟨249, true, (103927/250000)⟩⟩, ⟨.polynomial 119, [29, 126, 16, 76, 26, 128, 53], ⟨259, true, (80147/250000)⟩⟩, ⟨.polynomial 85, [3, 120, 17, 77, 34, 69, 104], ⟨257, true, (270239/1000000)⟩⟩]
def state95 : List Endpoint := [⟨257, true, (270239/1000000)⟩, ⟨259, true, (80147/250000)⟩, ⟨249, true, (103927/250000)⟩, ⟨46, true, (13849/50000)⟩, ⟨58, true, (450937/1000000)⟩, ⟨579, true, (64189/500000)⟩, ⟨689, true, (118689/500000)⟩, ⟨168, true, (9101/50000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨257, true, (270239/1000000)⟩, ⟨259, true, (80147/250000)⟩, ⟨249, true, (103927/250000)⟩, ⟨46, true, (13849/50000)⟩, ⟨58, true, (450937/1000000)⟩, ⟨579, true, (64189/500000)⟩, ⟨689, true, (118689/500000)⟩, ⟨168, true, (9101/50000)⟩, ⟨568, true, (32747/200000)⟩, ⟨468, true, (137161/1000000)⟩, ⟨137, true, (162427/1000000)⟩, ⟨789, true, (5023/20000)⟩, ⟨179, true, (46611/500000)⟩, ⟨479, true, (169991/1000000)⟩, ⟨379, true, (189703/1000000)⟩, ⟨127, true, (43537/250000)⟩, ⟨17, true, (12141/125000)⟩, ⟨18, true, (164471/500000)⟩, ⟨489, true, (100897/500000)⟩, ⟨239, true, (74341/250000)⟩, ⟨24, true, (382319/1000000)⟩, ⟨389, true, (422951/1000000)⟩, ⟨378, true, (169889/500000)⟩, ⟨135, true, (36749/62500)⟩, ⟨349, true, (118619/250000)⟩, ⟨347, true, (45091/100000)⟩, ⟨289, true, (119669/200000)⟩, ⟨129, true, (8997/25000)⟩, ⟨128, true, (612407/1000000)⟩, ⟨248, true, (323/1000)⟩, ⟨124, true, (120497/200000)⟩, ⟨14, true, (87161/250000)⟩, ⟨39, true, (62647/100000)⟩, ⟨37, true, (344083/1000000)⟩, ⟨126, true, (338233/1000000)⟩, ⟨16, true, (13659/62500)⟩, ⟨236, false, (254281/1000000)⟩, ⟨69, true, (435967/1000000)⟩, ⟨469, true, (72119/250000)⟩, ⟨237, false, (433873/1000000)⟩, ⟨167, true, (10907/100000)⟩, ⟨269, false, (226737/500000)⟩, ⟨13, true, (14117/50000)⟩, ⟨148, true, (238421/500000)⟩, ⟨134, true, (703511/1000000)⟩, ⟨38, true, (340187/1000000)⟩, ⟨34, true, (520843/1000000)⟩, ⟨29, true, (194949/500000)⟩, ⟨28, true, (371539/1000000)⟩, ⟨189, true, (227569/500000)⟩, ⟨136, true, (76627/500000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨456, true, (135317/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨124, false, (868639320777/1000000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (40693820481/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 38, 39, 40, 43, 44, 45, 46, 47, 54, 59, 62, 64, 67, 69, 71, 72, 73, 74, 77, 83, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 86, [78, 48, 37, 86, 32, 83, 64], ⟨36, true, (30929/200000)⟩⟩, ⟨.polynomial 28, [76, 27, 73, 3, 44, 83, 66], ⟨478, true, (294051/1000000)⟩⟩, ⟨.polynomial 29, [94, 12, 56, 44, 93, 46, 64], ⟨47, true, (39991/250000)⟩⟩, ⟨.polynomial 88, [88, 53, 59, 60, 87, 26, 66], ⟨256, true, (35839/250000)⟩⟩, ⟨.polynomial 106, [32, 82, 53, 91, 31, 83, 68], ⟨136, true, (76969/500000)⟩⟩, ⟨.polynomial 31, [88, 37, 95, 24, 53, 83, 66], ⟨26, true, (186049/1000000)⟩⟩, ⟨.polynomial 120, [54, 19, 32, 3, 53, 4, 73], ⟨247, true, (170331/500000)⟩⟩, ⟨.polynomial 89, [50, 7, 35, 61, 36, 81, 73], ⟨578, true, (3499/12500)⟩⟩]
def state96 : List Endpoint := [⟨578, true, (3499/12500)⟩, ⟨247, true, (170331/500000)⟩, ⟨26, true, (186049/1000000)⟩, ⟨136, true, (76969/500000)⟩, ⟨256, true, (35839/250000)⟩, ⟨47, true, (39991/250000)⟩, ⟨478, true, (294051/1000000)⟩, ⟨36, true, (30929/200000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 108, [90, 43, 97, 42, 55, 48, 66], ⟨169, true, (43559/125000)⟩⟩, ⟨.polynomial 34, [29, 81, 38, 25, 57, 84, 64], ⟨48, true, (389537/1000000)⟩⟩, ⟨.polynomial 128, [55, 22, 31, 26, 42, 82, 77], ⟨137, true, (20403/125000)⟩⟩, ⟨.polynomial 35, [93, 28, 100, 39, 58, 83, 70], ⟨27, true, (40989/200000)⟩⟩, ⟨.polynomial 35, [94, 29, 101, 40, 59, 84, 70], ⟨189, true, (114369/250000)⟩⟩, ⟨.polynomial 38, [101, 4, 43, 91, 70, 51, 76], ⟨269, true, (13553/50000)⟩⟩, ⟨.polynomial 109, [60, 86, 45, 36, 56, 12, 77], ⟨78, true, (289827/1000000)⟩⟩, ⟨.polynomial 41, [9, 105, 98], ⟨28, true, (372049/1000000)⟩⟩]
def state97 : List Endpoint := [⟨28, true, (372049/1000000)⟩, ⟨78, true, (289827/1000000)⟩, ⟨269, true, (13553/50000)⟩, ⟨189, true, (114369/250000)⟩, ⟨27, true, (40989/200000)⟩, ⟨137, true, (20403/125000)⟩, ⟨48, true, (389537/1000000)⟩, ⟨169, true, (43559/125000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 42, [4, 105, 98], ⟨29, true, (78189/200000)⟩⟩, ⟨.polynomial 110, [16, 20, 98], ⟨34, true, (4197/8000)⟩⟩, ⟨.polynomial 90, [17, 108, 97], ⟨38, true, (68129/200000)⟩⟩, ⟨.polynomial 92, [52, 108, 33], ⟨39, true, (313393/500000)⟩⟩, ⟨.polynomial 43, [17, 36, 95], ⟨14, true, (87523/250000)⟩⟩, ⟨.polynomial 44, [18, 110, 34], ⟨49, true, (84591/200000)⟩⟩, ⟨.polynomial 121, [113, 38, 96], ⟨15, true, (35391/125000)⟩⟩, ⟨.polynomial 129, [114, 112, 28], ⟨59, true, (157189/500000)⟩⟩]
def state98 : List Endpoint := [⟨59, true, (157189/500000)⟩, ⟨15, true, (35391/125000)⟩, ⟨49, true, (84591/200000)⟩, ⟨14, true, (87523/250000)⟩, ⟨39, true, (313393/500000)⟩, ⟨38, true, (68129/200000)⟩, ⟨34, true, (4197/8000)⟩, ⟨29, true, (78189/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨59, true, (157189/500000)⟩, ⟨15, true, (35391/125000)⟩, ⟨49, true, (84591/200000)⟩, ⟨14, true, (87523/250000)⟩, ⟨39, true, (313393/500000)⟩, ⟨38, true, (68129/200000)⟩, ⟨34, true, (4197/8000)⟩, ⟨29, true, (78189/200000)⟩, ⟨28, true, (372049/1000000)⟩, ⟨78, true, (289827/1000000)⟩, ⟨269, true, (13553/50000)⟩, ⟨189, true, (114369/250000)⟩, ⟨27, true, (40989/200000)⟩, ⟨137, true, (20403/125000)⟩, ⟨48, true, (389537/1000000)⟩, ⟨578, true, (3499/12500)⟩, ⟨247, true, (170331/500000)⟩, ⟨26, true, (186049/1000000)⟩, ⟨136, true, (76969/500000)⟩, ⟨256, true, (35839/250000)⟩, ⟨47, true, (39991/250000)⟩, ⟨478, true, (294051/1000000)⟩, ⟨36, true, (30929/200000)⟩, ⟨259, true, (80147/250000)⟩, ⟨249, true, (103927/250000)⟩, ⟨58, true, (450937/1000000)⟩, ⟨689, true, (118689/500000)⟩, ⟨168, true, (9101/50000)⟩, ⟨568, true, (32747/200000)⟩, ⟨468, true, (137161/1000000)⟩, ⟨789, true, (5023/20000)⟩, ⟨179, true, (46611/500000)⟩, ⟨379, true, (189703/1000000)⟩, ⟨127, true, (43537/250000)⟩, ⟨17, true, (12141/125000)⟩, ⟨18, true, (164471/500000)⟩, ⟨489, true, (100897/500000)⟩, ⟨349, true, (118619/250000)⟩, ⟨347, true, (45091/100000)⟩, ⟨126, true, (338233/1000000)⟩, ⟨236, false, (254281/1000000)⟩, ⟨237, false, (433873/1000000)⟩, ⟨269, false, (226737/500000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨23, false, (5107634881/15625000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 48, 49, 58, 60, 63, 65, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 45, [9, 78, 30], ⟨89, true, (633977/1000000)⟩⟩, ⟨.polynomial 93, [42, 48, 14], ⟨123, false, (265583/500000)⟩⟩, ⟨.polynomial 94, [42, 44, 70], ⟨239, false, (122951/200000)⟩⟩, ⟨.polynomial 122, [19, 36, 68], ⟨124, true, (60781/100000)⟩⟩, ⟨.polynomial 95, [78, 77, 33], ⟨248, true, (323161/1000000)⟩⟩, ⟨.polynomial 46, [24, 78, 33], ⟨258, true, (400091/1000000)⟩⟩, ⟨.polynomial 96, [45, 79, 33], ⟨128, true, (613253/1000000)⟩⟩, ⟨.polynomial 97, [54, 0, 69], ⟨278, true, (55717/125000)⟩⟩]
def state99 : List Endpoint := [⟨278, true, (55717/125000)⟩, ⟨128, true, (613253/1000000)⟩, ⟨258, true, (400091/1000000)⟩, ⟨248, true, (323161/1000000)⟩, ⟨124, true, (60781/100000)⟩, ⟨239, false, (122951/200000)⟩, ⟨123, false, (265583/500000)⟩, ⟨89, true, (633977/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 47, [41, 80, 39], ⟨129, true, (36037/100000)⟩⟩, ⟨.polynomial 48, [82, 19, 35], ⟨289, true, (300719/500000)⟩⟩, ⟨.polynomial 49, [48, 23, 75], ⟨134, true, (353567/500000)⟩⟩, ⟨.polynomial 140, [24, 43, 42], ⟨139, true, (446149/1000000)⟩⟩, ⟨.polynomial 52, [77, 33, 74], ⟨148, true, (480051/1000000)⟩⟩, ⟨.polynomial 113, [77, 28, 75], ⟨158, true, (1456/3125)⟩⟩, ⟨.polynomial 114, [25, 65], ⟨149, true, (33469/200000)⟩⟩, ⟨.polynomial 54, [13], ⟨234, false, (265583/500000)⟩⟩]
def state100 : List Endpoint := [⟨234, false, (265583/500000)⟩, ⟨149, true, (33469/200000)⟩, ⟨158, true, (1456/3125)⟩, ⟨148, true, (480051/1000000)⟩, ⟨139, true, (446149/1000000)⟩, ⟨134, true, (353567/500000)⟩, ⟨289, true, (300719/500000)⟩, ⟨129, true, (36037/100000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 55, [17], ⟨13, true, (35391/125000)⟩⟩, ⟨.polynomial 56, [6], ⟨145, false, (146433/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [78, 91, 97, 35, 32, 13], ⟨468, true, (8613/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [79, 92, 98, 36, 44, 13], ⟨568, true, (41139/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [80, 93, 99, 37, 54, 53, 82], ⟨167, true, (109489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [81, 94, 100, 38, 56, 14], ⟨168, true, (22773/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [82, 95, 101, 39, 31, 14], ⟨678, true, (142229/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [83, 96, 102, 40, 22, 13], ⟨689, true, (238881/1000000)⟩⟩]
def state101 : List Endpoint := [⟨689, true, (238881/1000000)⟩, ⟨678, true, (142229/1000000)⟩, ⟨168, true, (22773/125000)⟩, ⟨167, true, (109489/1000000)⟩, ⟨568, true, (41139/250000)⟩, ⟨468, true, (8613/62500)⟩, ⟨145, false, (146433/500000)⟩, ⟨13, true, (35391/125000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [83, 96, 102, 36, 32, 81], ⟨78, false, (80017/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [84, 97, 103, 37, 86, 22], ⟨237, false, (430921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [85, 98, 104, 38, 48, 102, 94], ⟨367, true, (21111/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [86, 99, 105, 39, 29, 51], ⟨479, true, (21351/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [87, 100, 106, 40, 28, 51], ⟨579, true, (129321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [88, 101, 107, 41, 28, 19], ⟨789, true, (251613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 99, 109, 52, 50, 68, 51], ⟨467, true, (254487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [89, 100, 110, 53, 33, 68, 67], ⟨469, true, (146313/500000)⟩⟩]
def state102 : List Endpoint := [⟨469, true, (146313/500000)⟩, ⟨467, true, (254487/1000000)⟩, ⟨789, true, (251613/1000000)⟩, ⟨579, true, (129321/1000000)⟩, ⟨479, true, (21351/125000)⟩, ⟨367, true, (21111/200000)⟩, ⟨237, false, (430921/1000000)⟩, ⟨78, false, (80017/200000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [16, 103, 106, 108, 39, 36, 34], ⟨69, true, (218921/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [78, 2, 6, 104, 16, 36, 67], ⟨16, true, (220159/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [86, 10, 102, 103, 82, 27, 25], ⟨126, true, (169347/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [86, 97, 56, 100, 38, 70], ⟨17, true, (12167/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [87, 98, 57, 101, 32, 29], ⟨127, true, (175033/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [87, 7, 68, 99, 20, 42, 41], ⟨37, true, (34491/100000)⟩⟩, ⟨.polynomial 57, [0, 116, 70], ⟨39, true, (627613/1000000)⟩⟩, ⟨.polynomial 130, [59, 3, 104], ⟨14, true, (3503/10000)⟩⟩]
def state103 : List Endpoint := [⟨14, true, (3503/10000)⟩, ⟨39, true, (627613/1000000)⟩, ⟨37, true, (34491/100000)⟩, ⟨127, true, (175033/1000000)⟩, ⟨17, true, (12167/125000)⟩, ⟨126, true, (169347/500000)⟩, ⟨16, true, (220159/1000000)⟩, ⟨69, true, (218921/500000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨14, true, (3503/10000)⟩, ⟨39, true, (627613/1000000)⟩, ⟨37, true, (34491/100000)⟩, ⟨127, true, (175033/1000000)⟩, ⟨126, true, (169347/500000)⟩, ⟨16, true, (220159/1000000)⟩, ⟨69, true, (218921/500000)⟩, ⟨469, true, (146313/500000)⟩, ⟨467, true, (254487/1000000)⟩, ⟨789, true, (251613/1000000)⟩, ⟨579, true, (129321/1000000)⟩, ⟨479, true, (21351/125000)⟩, ⟨367, true, (21111/200000)⟩, ⟨237, false, (430921/1000000)⟩, ⟨78, false, (80017/200000)⟩, ⟨689, true, (238881/1000000)⟩, ⟨678, true, (142229/1000000)⟩, ⟨168, true, (22773/125000)⟩, ⟨167, true, (109489/1000000)⟩, ⟨568, true, (41139/250000)⟩, ⟨468, true, (8613/62500)⟩, ⟨145, false, (146433/500000)⟩, ⟨13, true, (35391/125000)⟩, ⟨149, true, (33469/200000)⟩, ⟨158, true, (1456/3125)⟩, ⟨148, true, (480051/1000000)⟩, ⟨139, true, (446149/1000000)⟩, ⟨134, true, (353567/500000)⟩, ⟨278, true, (55717/125000)⟩, ⟨38, true, (68129/200000)⟩, ⟨34, true, (4197/8000)⟩, ⟨29, true, (78189/200000)⟩, ⟨28, true, (372049/1000000)⟩, ⟨78, true, (289827/1000000)⟩, ⟨269, true, (13553/50000)⟩, ⟨189, true, (114369/250000)⟩, ⟨27, true, (40989/200000)⟩, ⟨48, true, (389537/1000000)⟩, ⟨247, true, (170331/500000)⟩, ⟨26, true, (186049/1000000)⟩, ⟨136, true, (76969/500000)⟩, ⟨256, true, (35839/250000)⟩, ⟨47, true, (39991/250000)⟩, ⟨259, true, (80147/250000)⟩, ⟨179, true, (46611/500000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨128, false, (155313/200000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 32, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 63, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 58, [42, 79, 11], ⟨49, true, (105943/250000)⟩⟩, ⟨.polynomial 59, [82, 80, 11], ⟨59, true, (315321/1000000)⟩⟩, ⟨.polynomial 132, [35, 81, 11], ⟨89, true, (15861/25000)⟩⟩, ⟨.polynomial 123, [41, 6, 69], ⟨124, true, (121739/200000)⟩⟩, ⟨.polynomial 61, [79, 78, 24], ⟨248, true, (10119/31250)⟩⟩, ⟨.polynomial 62, [46, 79, 24], ⟨258, true, (25057/62500)⟩⟩, ⟨.polynomial 63, [10, 80, 23], ⟨128, true, (306939/500000)⟩⟩, ⟨.polynomial 3, [10, 80, 51], ⟨129, true, (72251/200000)⟩⟩]
def state104 : List Endpoint := [⟨129, true, (72251/200000)⟩, ⟨128, true, (306939/500000)⟩, ⟨258, true, (25057/62500)⟩, ⟨248, true, (10119/31250)⟩, ⟨124, true, (121739/200000)⟩, ⟨89, true, (15861/25000)⟩, ⟨59, true, (315321/1000000)⟩, ⟨49, true, (105943/250000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 100, [82, 42, 23], ⟨289, true, (602941/1000000)⟩⟩, ⟨.polynomial 65, [81, 21, 17], ⟨347, true, (226521/500000)⟩⟩, ⟨.polynomial 66, [82, 79, 17], ⟨349, true, (239313/500000)⟩⟩, ⟨.polynomial 67, [51, 81, 28], ⟨138, true, (214561/500000)⟩⟩, ⟨.polynomial 69, [24, 82, 28], ⟨378, true, (21299/62500)⟩⟩, ⟨.polynomial 124, [83, 82, 28], ⟨389, true, (424881/1000000)⟩⟩, ⟨.polynomial 101, [46, 13, 45, 51, 73], ⟨24, true, (193017/500000)⟩⟩, ⟨.polynomial 74, [93, 41, 65, 4, 71], ⟨239, true, (37401/125000)⟩⟩]
def state105 : List Endpoint := [⟨239, true, (37401/125000)⟩, ⟨24, true, (193017/500000)⟩, ⟨389, true, (424881/1000000)⟩, ⟨378, true, (21299/62500)⟩, ⟨138, true, (214561/500000)⟩, ⟨349, true, (239313/500000)⟩, ⟨347, true, (226521/500000)⟩, ⟨289, true, (602941/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 115, [84, 39, 83, 41, 37], ⟨489, true, (205581/1000000)⟩⟩, ⟨.polynomial 76, [85, 81, 84, 41, 38], ⟨589, true, (35497/200000)⟩⟩, ⟨.polynomial 77, [40, 43, 18, 6, 74], ⟨18, true, (16597/50000)⟩⟩, ⟨.polynomial 125, [19, 82, 0, 85, 72], ⟨17, true, (19559/200000)⟩⟩, ⟨.polynomial 15, [16, 83, 13, 86, 73], ⟨127, true, (175249/1000000)⟩⟩, ⟨.polynomial 80, [23, 94, 100, 66, 72], ⟨379, true, (189987/1000000)⟩⟩, ⟨.polynomial 134, [64, 95, 101, 60, 73], ⟨479, true, (172037/1000000)⟩⟩, ⟨.polynomial 141, [3, 96, 102, 2, 74], ⟨179, true, (9383/100000)⟩⟩]
def state106 : List Endpoint := [⟨179, true, (9383/100000)⟩, ⟨479, true, (172037/1000000)⟩, ⟨379, true, (189987/1000000)⟩, ⟨127, true, (175249/1000000)⟩, ⟨17, true, (19559/200000)⟩, ⟨18, true, (16597/50000)⟩, ⟨589, true, (35497/200000)⟩, ⟨489, true, (205581/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 20, [57, 97, 103, 52, 75], ⟨789, true, (63193/250000)⟩⟩, ⟨.polynomial 139, [27, 88, 5, 12, 39], ⟨137, true, (81737/500000)⟩⟩, ⟨.polynomial 82, [63, 100, 106, 21, 88], ⟨468, true, (137933/1000000)⟩⟩, ⟨.polynomial 103, [8, 101, 107, 20, 89], ⟨168, true, (45721/250000)⟩⟩, ⟨.polynomial 135, [108, 19, 25, 102, 90], ⟨689, true, (239261/1000000)⟩⟩, ⟨.polynomial 126, [27, 102, 108, 72, 90], ⟨579, true, (129513/1000000)⟩⟩, ⟨.polynomial 136, [26, 110, 55, 69, 25, 35, 76], ⟨46, true, (279707/1000000)⟩⟩, ⟨.polynomial 118, [26, 110, 14, 67, 22, 73, 45], ⟨249, true, (421649/1000000)⟩⟩]
def state107 : List Endpoint := [⟨249, true, (421649/1000000)⟩, ⟨46, true, (279707/1000000)⟩, ⟨579, true, (129513/1000000)⟩, ⟨689, true, (239261/1000000)⟩, ⟨168, true, (45721/250000)⟩, ⟨468, true, (137933/1000000)⟩, ⟨137, true, (81737/500000)⟩, ⟨789, true, (63193/250000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨249, true, (421649/1000000)⟩, ⟨46, true, (279707/1000000)⟩, ⟨579, true, (129513/1000000)⟩, ⟨689, true, (239261/1000000)⟩, ⟨168, true, (45721/250000)⟩, ⟨468, true, (137933/1000000)⟩, ⟨137, true, (81737/500000)⟩, ⟨789, true, (63193/250000)⟩, ⟨179, true, (9383/100000)⟩, ⟨479, true, (172037/1000000)⟩, ⟨379, true, (189987/1000000)⟩, ⟨127, true, (175249/1000000)⟩, ⟨17, true, (19559/200000)⟩, ⟨18, true, (16597/50000)⟩, ⟨589, true, (35497/200000)⟩, ⟨489, true, (205581/1000000)⟩, ⟨239, true, (37401/125000)⟩, ⟨24, true, (193017/500000)⟩, ⟨389, true, (424881/1000000)⟩, ⟨378, true, (21299/62500)⟩, ⟨349, true, (239313/500000)⟩, ⟨347, true, (226521/500000)⟩, ⟨289, true, (602941/1000000)⟩, ⟨129, true, (72251/200000)⟩, ⟨128, true, (306939/500000)⟩, ⟨258, true, (25057/62500)⟩, ⟨248, true, (10119/31250)⟩, ⟨124, true, (121739/200000)⟩, ⟨14, true, (3503/10000)⟩, ⟨39, true, (627613/1000000)⟩, ⟨37, true, (34491/100000)⟩, ⟨126, true, (169347/500000)⟩, ⟨16, true, (220159/1000000)⟩, ⟨69, true, (218921/500000)⟩, ⟨469, true, (146313/500000)⟩, ⟨237, false, (430921/1000000)⟩, ⟨78, false, (80017/200000)⟩, ⟨167, true, (109489/1000000)⟩, ⟨13, true, (35391/125000)⟩, ⟨148, true, (480051/1000000)⟩, ⟨134, true, (353567/500000)⟩, ⟨38, true, (68129/200000)⟩, ⟨34, true, (4197/8000)⟩, ⟨29, true, (78189/200000)⟩, ⟨28, true, (372049/1000000)⟩, ⟨189, true, (114369/250000)⟩, ⟨27, true, (40989/200000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 36, 37, 38, 39, 45, 46, 50, 54, 57, 59, 61, 62, 63, 64, 67, 68, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 119, [25, 79, 14, 46, 22, 81, 36], ⟨259, true, (324263/1000000)⟩⟩, ⟨.polynomial 86, [70, 45, 34, 77, 30, 75, 59], ⟨36, true, (6201/40000)⟩⟩, ⟨.polynomial 28, [68, 24, 66, 2, 41, 75, 61], ⟨478, true, (148381/500000)⟩⟩, ⟨.polynomial 29, [85, 9, 52, 41, 84, 43, 59], ⟨47, true, (16073/100000)⟩⟩, ⟨.polynomial 106, [28, 73, 49, 81, 27, 74, 62], ⟨136, true, (154497/1000000)⟩⟩, ⟨.polynomial 31, [79, 34, 85, 21, 49, 74, 60], ⟨26, true, (186551/1000000)⟩⟩, ⟨.polynomial 120, [50, 15, 28, 2, 49, 3, 66], ⟨247, true, (21557/62500)⟩⟩, ⟨.polynomial 108, [80, 39, 86, 38, 50, 44, 59], ⟨169, true, (350213/1000000)⟩⟩]
def state108 : List Endpoint := [⟨169, true, (350213/1000000)⟩, ⟨247, true, (21557/62500)⟩, ⟨26, true, (186551/1000000)⟩, ⟨136, true, (154497/1000000)⟩, ⟨47, true, (16073/100000)⟩, ⟨478, true, (148381/500000)⟩, ⟨36, true, (6201/40000)⟩, ⟨259, true, (324263/1000000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 34, [25, 72, 34, 20, 52, 74, 58], ⟨48, true, (24511/62500)⟩⟩, ⟨.polynomial 128, [50, 17, 27, 21, 38, 73, 69], ⟨137, true, (82127/500000)⟩⟩, ⟨.polynomial 35, [83, 23, 89, 34, 53, 74, 63], ⟨27, true, (41159/200000)⟩⟩, ⟨.polynomial 35, [84, 24, 90, 35, 54, 75, 63], ⟨189, true, (114843/250000)⟩⟩, ⟨.polynomial 38, [90, 4, 39, 81, 63, 46, 69], ⟨269, true, (68409/250000)⟩⟩, ⟨.polynomial 109, [55, 77, 41, 32, 51, 10, 70], ⟨78, true, (58491/200000)⟩⟩, ⟨.polynomial 41, [8, 94, 88], ⟨28, true, (372551/1000000)⟩⟩, ⟨.polynomial 42, [4, 94, 88], ⟨29, true, (78359/200000)⟩⟩]
def state109 : List Endpoint := [⟨29, true, (78359/200000)⟩, ⟨28, true, (372551/1000000)⟩, ⟨78, true, (58491/200000)⟩, ⟨269, true, (68409/250000)⟩, ⟨189, true, (114843/250000)⟩, ⟨27, true, (41159/200000)⟩, ⟨137, true, (82127/500000)⟩, ⟨48, true, (24511/62500)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 110, [14, 17, 88], ⟨34, true, (131933/250000)⟩⟩, ⟨.polynomial 90, [15, 97, 87], ⟨38, true, (13641/40000)⟩⟩, ⟨.polynomial 92, [48, 97, 28], ⟨39, true, (627897/1000000)⟩⟩, ⟨.polynomial 43, [15, 31, 85], ⟨14, true, (14061/40000)⟩⟩, ⟨.polynomial 44, [16, 99, 29], ⟨49, true, (425767/1000000)⟩⟩, ⟨.polynomial 121, [102, 33, 86], ⟨15, true, (56759/200000)⟩⟩, ⟨.polynomial 129, [103, 101, 24], ⟨59, true, (315513/1000000)⟩⟩, ⟨.polynomial 45, [9, 102, 30], ⟨89, true, (638227/1000000)⟩⟩]
def state110 : List Endpoint := [⟨89, true, (638227/1000000)⟩, ⟨59, true, (315513/1000000)⟩, ⟨15, true, (56759/200000)⟩, ⟨49, true, (425767/1000000)⟩, ⟨14, true, (14061/40000)⟩, ⟨39, true, (627897/1000000)⟩, ⟨38, true, (13641/40000)⟩, ⟨34, true, (131933/250000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def kept111 : List Endpoint := [⟨89, true, (638227/1000000)⟩, ⟨59, true, (315513/1000000)⟩, ⟨15, true, (56759/200000)⟩, ⟨49, true, (425767/1000000)⟩, ⟨14, true, (14061/40000)⟩, ⟨39, true, (627897/1000000)⟩, ⟨38, true, (13641/40000)⟩, ⟨34, true, (131933/250000)⟩, ⟨29, true, (78359/200000)⟩, ⟨28, true, (372551/1000000)⟩, ⟨78, true, (58491/200000)⟩, ⟨269, true, (68409/250000)⟩, ⟨189, true, (114843/250000)⟩, ⟨27, true, (41159/200000)⟩, ⟨137, true, (82127/500000)⟩, ⟨48, true, (24511/62500)⟩, ⟨247, true, (21557/62500)⟩, ⟨26, true, (186551/1000000)⟩, ⟨136, true, (154497/1000000)⟩, ⟨47, true, (16073/100000)⟩, ⟨478, true, (148381/500000)⟩, ⟨36, true, (6201/40000)⟩, ⟨259, true, (324263/1000000)⟩, ⟨249, true, (421649/1000000)⟩, ⟨689, true, (239261/1000000)⟩, ⟨168, true, (45721/250000)⟩, ⟨468, true, (137933/1000000)⟩, ⟨179, true, (9383/100000)⟩, ⟨379, true, (189987/1000000)⟩, ⟨127, true, (175249/1000000)⟩, ⟨17, true, (19559/200000)⟩, ⟨18, true, (16597/50000)⟩, ⟨489, true, (205581/1000000)⟩, ⟨349, true, (239313/500000)⟩, ⟨347, true, (226521/500000)⟩, ⟨126, true, (169347/500000)⟩, ⟨237, false, (430921/1000000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨347, false, (601767/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨38, false, (101125778473/200000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩]
theorem retainChecked111 : references state110 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 32, 34, 35, 36, 37, 39, 44, 45, 55, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept111 := by decide +kernel

def steps111 : List Step := [⟨.polynomial 93, [36, 40, 14], ⟨123, false, (32949/62500)⟩⟩, ⟨.polynomial 122, [17, 30, 57], ⟨124, true, (613161/1000000)⟩⟩, ⟨.polynomial 95, [67, 66, 28], ⟨248, true, (323933/1000000)⟩⟩, ⟨.polynomial 96, [38, 67, 28], ⟨128, true, (307289/500000)⟩⟩, ⟨.polynomial 97, [44, 0, 58], ⟨278, true, (447061/1000000)⟩⟩, ⟨.polynomial 47, [34, 68, 32], ⟨129, true, (362079/1000000)⟩⟩, ⟨.polynomial 48, [70, 17, 30], ⟨289, true, (605897/1000000)⟩⟩, ⟨.polynomial 49, [41, 21, 63], ⟨134, true, (88787/125000)⟩⟩]
def state111 : List Endpoint := [⟨134, true, (88787/125000)⟩, ⟨289, true, (605897/1000000)⟩, ⟨129, true, (362079/1000000)⟩, ⟨278, true, (447061/1000000)⟩, ⟨128, true, (307289/500000)⟩, ⟨248, true, (323933/1000000)⟩, ⟨124, true, (613161/1000000)⟩, ⟨123, false, (32949/62500)⟩] ++ kept111
theorem checked111 : replayWithCorners facts clauses kept111 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 140, [22, 36, 35], ⟨139, true, (448071/1000000)⟩⟩, ⟨.polynomial 52, [65, 29, 63], ⟨148, true, (241381/500000)⟩⟩, ⟨.polynomial 114, [22, 54], ⟨149, true, (168039/1000000)⟩⟩, ⟨.polynomial 54, [10], ⟨234, false, (32949/62500)⟩⟩, ⟨.polynomial 55, [14], ⟨13, true, (56759/200000)⟩⟩, ⟨.polynomial 56, [5], ⟨145, false, (36213/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [67, 78, 84, 31, 29, 11], ⟨468, true, (138467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [68, 79, 85, 32, 45, 44, 69], ⟨167, true, (10983/100000)⟩⟩]
def state112 : List Endpoint := [⟨167, true, (10983/100000)⟩, ⟨468, true, (138467/1000000)⟩, ⟨145, false, (36213/125000)⟩, ⟨13, true, (56759/200000)⟩, ⟨234, false, (32949/62500)⟩, ⟨149, true, (168039/1000000)⟩, ⟨148, true, (241381/500000)⟩, ⟨139, true, (448071/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [69, 80, 86, 33, 47, 12], ⟨168, true, (9151/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [70, 81, 87, 34, 27, 12], ⟨678, true, (142993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [71, 82, 88, 35, 18, 11], ⟨689, true, (48113/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [71, 82, 88, 32, 28, 69], ⟨78, false, (199991/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [72, 83, 89, 33, 41, 87, 79], ⟨367, true, (3301/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [73, 84, 90, 34, 24, 44], ⟨479, true, (17259/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [74, 85, 91, 35, 23, 44], ⟨579, true, (130301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [75, 86, 92, 36, 23, 16], ⟨789, true, (253387/1000000)⟩⟩]
def state113 : List Endpoint := [⟨789, true, (253387/1000000)⟩, ⟨579, true, (130301/1000000)⟩, ⟨479, true, (17259/100000)⟩, ⟨367, true, (3301/31250)⟩, ⟨78, false, (199991/500000)⟩, ⟨689, true, (48113/200000)⟩, ⟨678, true, (142993/1000000)⟩, ⟨168, true, (9151/50000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [75, 84, 94, 45, 43, 58, 44], ⟨467, true, (256201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [76, 85, 95, 46, 28, 58, 57], ⟨469, true, (2963/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [14, 88, 91, 93, 34, 31, 29], ⟨69, true, (219719/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [65, 2, 6, 89, 14, 31, 57], ⟨16, true, (110761/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [73, 9, 87, 88, 69, 24, 22], ⟨126, true, (33913/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [73, 83, 49, 85, 33, 60], ⟨17, true, (97971/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [74, 84, 50, 86, 28, 26], ⟨127, true, (17599/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [74, 7, 58, 85, 18, 37, 36], ⟨37, true, (172829/500000)⟩⟩]
def state114 : List Endpoint := [⟨37, true, (172829/500000)⟩, ⟨127, true, (17599/100000)⟩, ⟨17, true, (97971/1000000)⟩, ⟨126, true, (33913/100000)⟩, ⟨16, true, (110761/500000)⟩, ⟨69, true, (219719/500000)⟩, ⟨469, true, (2963/10000)⟩, ⟨467, true, (256201/1000000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def kept115 : List Endpoint := [⟨37, true, (172829/500000)⟩, ⟨127, true, (17599/100000)⟩, ⟨17, true, (97971/1000000)⟩, ⟨126, true, (33913/100000)⟩, ⟨16, true, (110761/500000)⟩, ⟨69, true, (219719/500000)⟩, ⟨469, true, (2963/10000)⟩, ⟨789, true, (253387/1000000)⟩, ⟨579, true, (130301/1000000)⟩, ⟨479, true, (17259/100000)⟩, ⟨367, true, (3301/31250)⟩, ⟨78, false, (199991/500000)⟩, ⟨689, true, (48113/200000)⟩, ⟨678, true, (142993/1000000)⟩, ⟨168, true, (9151/50000)⟩, ⟨167, true, (10983/100000)⟩, ⟨468, true, (138467/1000000)⟩, ⟨145, false, (36213/125000)⟩, ⟨13, true, (56759/200000)⟩, ⟨149, true, (168039/1000000)⟩, ⟨148, true, (241381/500000)⟩, ⟨139, true, (448071/1000000)⟩, ⟨134, true, (88787/125000)⟩, ⟨278, true, (447061/1000000)⟩, ⟨38, true, (13641/40000)⟩, ⟨34, true, (131933/250000)⟩, ⟨29, true, (78359/200000)⟩, ⟨28, true, (372551/1000000)⟩, ⟨78, true, (58491/200000)⟩, ⟨269, true, (68409/250000)⟩, ⟨27, true, (41159/200000)⟩, ⟨48, true, (24511/62500)⟩, ⟨247, true, (21557/62500)⟩, ⟨136, true, (154497/1000000)⟩, ⟨47, true, (16073/100000)⟩, ⟨259, true, (324263/1000000)⟩, ⟨379, true, (189987/1000000)⟩, ⟨237, true, (207949/1000000)⟩, ⟨457, true, (34393/250000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨148, false, (64878463847/100000000000)⟩, ⟨389, false, (161878436099/250000000000)⟩, ⟨135, false, (171261/200000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨289, false, (862359/1000000)⟩, ⟨129, false, (14735214047/31250000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨29, false, (28539195583/62500000000)⟩, ⟨28, false, (240482124759/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (40276242811/200000000000)⟩]
theorem retainChecked115 : references state114 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 38, 39, 40, 41, 42, 43, 45, 47, 48, 50, 51, 54, 60, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104] = some kept115 := by decide +kernel

def steps115 : List Step := [⟨.polynomial 57, [0, 66, 36], ⟨39, true, (125729/200000)⟩⟩, ⟨.polynomial 130, [35, 3, 55], ⟨14, true, (351701/1000000)⟩⟩, ⟨.polynomial 58, [36, 68, 11], ⟨49, true, (5329/12500)⟩⟩, ⟨.polynomial 59, [71, 69, 11], ⟨59, true, (316301/1000000)⟩⟩, ⟨.polynomial 132, [32, 70, 11], ⟨89, true, (319421/500000)⟩⟩, ⟨.polynomial 123, [37, 6, 59], ⟨124, true, (306951/500000)⟩⟩, ⟨.polynomial 61, [69, 68, 22], ⟨248, true, (324467/1000000)⟩⟩, ⟨.polynomial 63, [10, 69, 21], ⟨128, true, (12303/20000)⟩⟩]
def state115 : List Endpoint := [⟨128, true, (12303/20000)⟩, ⟨248, true, (324467/1000000)⟩, ⟨124, true, (306951/500000)⟩, ⟨89, true, (319421/500000)⟩, ⟨59, true, (316301/1000000)⟩, ⟨49, true, (5329/12500)⟩, ⟨14, true, (351701/1000000)⟩, ⟨39, true, (125729/200000)⟩] ++ kept115
theorem checked115 : replayWithCorners facts clauses kept115 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 100, [70, 37, 20], ⟨289, true, (607201/1000000)⟩⟩, ⟨.polynomial 66, [69, 66, 15], ⟨349, true, (4823/10000)⟩⟩, ⟨.polynomial 67, [43, 68, 24], ⟨138, true, (430517/1000000)⟩⟩, ⟨.polynomial 69, [21, 69, 24], ⟨378, true, (2733/8000)⟩⟩, ⟨.polynomial 124, [70, 69, 24], ⟨389, true, (85313/200000)⟩⟩, ⟨.polynomial 101, [40, 10, 39, 44, 62], ⟨24, true, (389181/1000000)⟩⟩, ⟨.polynomial 74, [79, 35, 54, 4, 60], ⟨239, true, (301019/1000000)⟩⟩, ⟨.polynomial 115, [71, 34, 70, 35, 32], ⟨489, true, (104459/500000)⟩⟩]
def state116 : List Endpoint := [⟨489, true, (104459/500000)⟩, ⟨239, true, (301019/1000000)⟩, ⟨24, true, (389181/1000000)⟩, ⟨389, true, (85313/200000)⟩, ⟨378, true, (2733/8000)⟩, ⟨138, true, (430517/1000000)⟩, ⟨349, true, (4823/10000)⟩, ⟨289, true, (607201/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 77, [34, 36, 14, 5, 62], ⟨18, true, (33447/100000)⟩⟩, ⟨.polynomial 125, [15, 69, 0, 71, 60], ⟨17, true, (98359/1000000)⟩⟩, ⟨.polynomial 15, [12, 70, 10, 72, 61], ⟨127, true, (88089/500000)⟩⟩, ⟨.polynomial 80, [19, 80, 85, 56, 60], ⟨379, true, (47561/250000)⟩⟩, ⟨.polynomial 141, [2, 81, 86, 1, 61], ⟨179, true, (94343/1000000)⟩⟩, ⟨.polynomial 20, [49, 82, 87, 44, 62], ⟨789, true, (254131/1000000)⟩⟩, ⟨.polynomial 139, [22, 74, 4, 10, 33], ⟨137, true, (164377/1000000)⟩⟩, ⟨.polynomial 82, [54, 85, 90, 16, 74], ⟨468, true, (138571/1000000)⟩⟩]
def state117 : List Endpoint := [⟨468, true, (138571/1000000)⟩, ⟨137, true, (164377/1000000)⟩, ⟨789, true, (254131/1000000)⟩, ⟨179, true, (94343/1000000)⟩, ⟨379, true, (47561/250000)⟩, ⟨127, true, (88089/500000)⟩, ⟨17, true, (98359/1000000)⟩, ⟨18, true, (33447/100000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 103, [7, 86, 91, 16, 75], ⟨168, true, (9181/50000)⟩⟩, ⟨.polynomial 135, [92, 16, 20, 87, 76], ⟨689, true, (30117/125000)⟩⟩, ⟨.polynomial 126, [22, 87, 92, 61, 76], ⟨579, true, (130461/1000000)⟩⟩, ⟨.polynomial 118, [20, 93, 11, 57, 18, 61, 38], ⟨249, true, (106733/250000)⟩⟩, ⟨.polynomial 86, [85, 55, 33, 92, 27, 90, 75], ⟨36, true, (155363/1000000)⟩⟩, ⟨.polynomial 28, [83, 20, 81, 1, 49, 90, 77], ⟨478, true, (299179/1000000)⟩⟩, ⟨.polynomial 29, [99, 7, 68, 48, 98, 52, 75], ⟨47, true, (161393/1000000)⟩⟩, ⟨.polynomial 31, [93, 30, 98, 16, 58, 88, 75], ⟨26, true, (23379/125000)⟩⟩]
def state118 : List Endpoint := [⟨26, true, (23379/125000)⟩, ⟨47, true, (161393/1000000)⟩, ⟨478, true, (299179/1000000)⟩, ⟨36, true, (155363/1000000)⟩, ⟨249, true, (106733/250000)⟩, ⟨579, true, (130461/1000000)⟩, ⟨689, true, (30117/125000)⟩, ⟨168, true, (9181/50000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def kept119 : List Endpoint := [⟨26, true, (23379/125000)⟩, ⟨47, true, (161393/1000000)⟩, ⟨478, true, (299179/1000000)⟩, ⟨36, true, (155363/1000000)⟩, ⟨579, true, (130461/1000000)⟩, ⟨689, true, (30117/125000)⟩, ⟨168, true, (9181/50000)⟩, ⟨468, true, (138571/1000000)⟩, ⟨789, true, (254131/1000000)⟩, ⟨179, true, (94343/1000000)⟩, ⟨379, true, (47561/250000)⟩, ⟨127, true, (88089/500000)⟩, ⟨17, true, (98359/1000000)⟩, ⟨18, true, (33447/100000)⟩, ⟨24, true, (389181/1000000)⟩, ⟨389, true, (85313/200000)⟩, ⟨378, true, (2733/8000)⟩, ⟨128, true, (12303/20000)⟩, ⟨248, true, (324467/1000000)⟩, ⟨124, true, (306951/500000)⟩, ⟨14, true, (351701/1000000)⟩, ⟨39, true, (125729/200000)⟩, ⟨37, true, (172829/500000)⟩, ⟨126, true, (33913/100000)⟩, ⟨16, true, (110761/500000)⟩, ⟨469, true, (2963/10000)⟩, ⟨167, true, (10983/100000)⟩, ⟨13, true, (56759/200000)⟩, ⟨38, true, (13641/40000)⟩, ⟨34, true, (131933/250000)⟩, ⟨29, true, (78359/200000)⟩, ⟨28, true, (372551/1000000)⟩, ⟨127, false, (260517/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨27, false, (67657/250000)⟩, ⟨189, false, (75511346663/125000000000)⟩, ⟨134, false, (172462895393/200000000000)⟩, ⟨89, false, (802912314451/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked119 : references state118 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 24, 25, 26, 30, 31, 32, 35, 36, 38, 47, 50, 56, 57, 58, 59, 71, 72, 73, 74, 78, 81, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100] = some kept119 := by decide +kernel

def steps119 : List Step := [⟨.polynomial 108, [45, 24, 49, 23, 30, 26, 34], ⟨169, true, (351669/1000000)⟩⟩, ⟨.polynomial 34, [15, 39, 19, 13, 32, 41, 33], ⟨48, true, (98607/250000)⟩⟩, ⟨.polynomial 128, [30, 11, 17, 14, 23, 40, 39], ⟨137, true, (165141/1000000)⟩⟩, ⟨.polynomial 35, [48, 16, 52, 20, 33, 41, 38], ⟨27, true, (206511/1000000)⟩⟩, ⟨.polynomial 35, [49, 17, 53, 21, 34, 42, 38], ⟨189, true, (46097/100000)⟩⟩, ⟨.polynomial 38, [53, 4, 24, 47, 38, 30, 41], ⟨269, true, (275857/1000000)⟩⟩, ⟨.polynomial 109, [35, 44, 26, 22, 33, 8, 42], ⟨78, true, (36839/125000)⟩⟩, ⟨.polynomial 41, [7, 57, 53], ⟨28, true, (46629/125000)⟩⟩]
def state119 : List Endpoint := [⟨28, true, (46629/125000)⟩, ⟨78, true, (36839/125000)⟩, ⟨269, true, (275857/1000000)⟩, ⟨189, true, (46097/100000)⟩, ⟨27, true, (206511/1000000)⟩, ⟨137, true, (165141/1000000)⟩, ⟨48, true, (98607/250000)⟩, ⟨169, true, (351669/1000000)⟩] ++ kept119
theorem checked119 : replayWithCorners facts clauses kept119 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 42, [4, 57, 53], ⟨29, true, (392511/1000000)⟩⟩, ⟨.polynomial 90, [12, 59, 52], ⟨38, true, (341363/1000000)⟩⟩, ⟨.polynomial 92, [32, 59, 20], ⟨39, true, (314451/500000)⟩⟩, ⟨.polynomial 43, [12, 23, 51], ⟨14, true, (22047/62500)⟩⟩, ⟨.polynomial 121, [63, 24, 51], ⟨15, true, (284359/1000000)⟩⟩, ⟨.polynomial 129, [64, 62, 17], ⟨59, true, (316461/1000000)⟩⟩, ⟨.polynomial 45, [7, 63, 22], ⟨89, true, (641843/1000000)⟩⟩, ⟨.polynomial 95, [62, 61, 22], ⟨248, true, (324571/1000000)⟩⟩]
def state120 : List Endpoint := [⟨248, true, (324571/1000000)⟩, ⟨89, true, (641843/1000000)⟩, ⟨59, true, (316461/1000000)⟩, ⟨15, true, (284359/1000000)⟩, ⟨14, true, (22047/62500)⟩, ⟨39, true, (314451/500000)⟩, ⟨38, true, (341363/1000000)⟩, ⟨29, true, (392511/1000000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def kept121 : List Endpoint := [⟨248, true, (324571/1000000)⟩, ⟨89, true, (641843/1000000)⟩, ⟨59, true, (316461/1000000)⟩, ⟨15, true, (284359/1000000)⟩, ⟨14, true, (22047/62500)⟩, ⟨39, true, (314451/500000)⟩, ⟨38, true, (341363/1000000)⟩, ⟨29, true, (392511/1000000)⟩, ⟨28, true, (46629/125000)⟩, ⟨269, true, (275857/1000000)⟩, ⟨189, true, (46097/100000)⟩, ⟨137, true, (165141/1000000)⟩, ⟨48, true, (98607/250000)⟩, ⟨478, true, (299179/1000000)⟩, ⟨689, true, (30117/125000)⟩, ⟨168, true, (9181/50000)⟩, ⟨179, true, (94343/1000000)⟩, ⟨379, true, (47561/250000)⟩, ⟨127, true, (88089/500000)⟩, ⟨18, true, (33447/100000)⟩, ⟨126, true, (33913/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩]
theorem retainChecked121 : references state120 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 18, 21, 22, 25, 26, 27, 29, 39, 54, 56, 57, 58, 59, 60, 61, 62] = some kept121 := by decide +kernel

def steps121 : List Step := [⟨.polynomial 96, [20, 28, 15], ⟨128, true, (2463/4000)⟩⟩, ⟨.polynomial 47, [19, 28, 17], ⟨129, true, (363521/1000000)⟩⟩, ⟨.polynomial 48, [30, 11, 16], ⟨289, true, (609793/1000000)⟩⟩, ⟨.polynomial 140, [14, 20, 19], ⟨139, true, (7027/15625)⟩⟩, ⟨.polynomial 142, [29, 28, 18], ⟨389, true, (53367/125000)⟩⟩, ⟨.polynomial 52, [27, 18, 26], ⟨148, true, (485179/1000000)⟩⟩, ⟨.polynomial 55, [9], ⟨13, true, (284359/1000000)⟩⟩]
def state121 : List Endpoint := [⟨13, true, (284359/1000000)⟩, ⟨148, true, (485179/1000000)⟩, ⟨389, true, (53367/125000)⟩, ⟨139, true, (7027/15625)⟩, ⟨289, true, (609793/1000000)⟩, ⟨129, true, (363521/1000000)⟩, ⟨128, true, (2463/4000)⟩] ++ kept121
theorem checked121 : replayWithCorners facts clauses kept121 steps121 = some state121 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-46629/125000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-392511/1000000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-341363/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-314451/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-284359/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-98607/250000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-641843/1000000),[])]
def factor7 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-33447/100000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[0]), ((-22047/62500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-316461/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-324571/1000000),[])]
def factor11 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-609793/1000000),[])]
def factor12 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-2463/4000),[])]
def factor13 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-363521/1000000),[])]
def factor14 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-53367/125000),[])]
def factor16 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-7027/15625),[])]
def factor17 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor18 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-485179/1000000),[])]
def factor19 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-46097/100000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (46629/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((46629/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (392511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((392511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (341363/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((341363/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (314451/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((314451/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (284359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((284359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (98607/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((98607/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (641843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((641843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (33447/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((33447/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (22047/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((22047/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (316461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((316461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (324571/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((324571/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (609793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((609793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (2463/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((2463/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (363521/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((363521/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (53367/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((53367/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (7027/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((7027/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (485179/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((485179/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (46097/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((46097/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((262007/1000000),(28011/62500)), ((40339/125000),(220163/500000)), ((85391/125000),(143431/200000)), ((160191/200000),(171261/200000)), ((686643/1000000),(833453/1000000)), ((182367/250000),(10257/12500)), ((464573/1000000),(408511/500000)), ((174269/1000000),(205249/500000)), ((79761/500000),(503321/1000000)), ((113719/250000),(775779/1000000)), ((244701/250000),1), ((9881/31250),(185563/500000)), ((350549/1000000),(391247/1000000)), ((958603/1000000),1)]

def box0 : Box := [((262007/1000000),(56857/125000)), ((40339/125000),(220163/500000)), ((85391/125000),(171261/200000)), ((326777/500000),(171261/200000)), ((115969/200000),(171261/200000)), ((594083/1000000),(54413/62500)), ((464573/1000000),(408511/500000)), ((174269/1000000),(205249/500000)), ((79761/500000),(503321/1000000)), ((113719/250000),(775779/1000000)), ((78951/100000),1), ((129563/500000),(514149/1000000)), ((25783/100000),(119041/250000)), ((854389/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(262007/1000000)⟩, ⟨1,1,true,(40339/125000)⟩, ⟨1,12,true,(25783/100000)⟩, ⟨1,13,true,(854389/1000000)⟩, ⟨2,11,true,(129563/500000)⟩, ⟨3,2,true,(85391/125000)⟩, ⟨4,5,true,(594083/1000000)⟩, ⟨5,3,true,(326777/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmppmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((262007/1000000),(28011/62500)), ((40339/125000),(220163/500000)), ((85391/125000),(171261/200000)), ((326777/500000),(171261/200000)), ((686643/1000000),(171261/200000)), ((614759/1000000),(54413/62500)), ((464573/1000000),(408511/500000)), ((174269/1000000),(205249/500000)), ((79761/500000),(503321/1000000)), ((113719/250000),(775779/1000000)), ((173571/200000),1), ((129563/500000),(461877/1000000)), ((25783/100000),(106873/250000)), ((451239/500000),1)]
def cutGroup1 : List Cut := [⟨5,11,false,(461877/1000000)⟩, ⟨6,0,false,(28011/62500)⟩, ⟨6,10,true,(173571/200000)⟩, ⟨6,13,true,(451239/500000)⟩, ⟨7,5,true,(596477/1000000)⟩, ⟨8,5,true,(614759/1000000)⟩, ⟨9,4,true,(686643/1000000)⟩, ⟨9,12,false,(106873/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((262007/1000000),(28011/62500)), ((40339/125000),(220163/500000)), ((85391/125000),(143431/200000)), ((738347/1000000),(171261/200000)), ((686643/1000000),(171261/200000)), ((182367/250000),(54413/62500)), ((464573/1000000),(408511/500000)), ((174269/1000000),(205249/500000)), ((79761/500000),(503321/1000000)), ((113719/250000),(775779/1000000)), ((908039/1000000),1), ((129563/500000),(94271/250000)), ((83759/250000),(106873/250000)), ((451239/500000),1)]
def cutGroup2 : List Cut := [⟨10,3,true,(738347/1000000)⟩, ⟨10,10,true,(453351/500000)⟩, ⟨10,11,false,(94271/250000)⟩, ⟨11,10,true,(908039/1000000)⟩, ⟨12,5,true,(182367/250000)⟩, ⟨13,12,true,(83759/250000)⟩, ⟨14,2,false,(211067/250000)⟩, ⟨15,2,false,(143431/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((262007/1000000),(28011/62500)), ((40339/125000),(220163/500000)), ((85391/125000),(143431/200000)), ((738347/1000000),(171261/200000)), ((686643/1000000),(833453/1000000)), ((182367/250000),(10257/12500)), ((464573/1000000),(408511/500000)), ((174269/1000000),(205249/500000)), ((79761/500000),(503321/1000000)), ((113719/250000),(775779/1000000)), ((244701/250000),1), ((9881/31250),(94271/250000)), ((350549/1000000),(391247/1000000)), ((958603/1000000),1)]
def cutGroup3 : List Cut := [⟨15,10,true,(244701/250000)⟩, ⟨15,11,true,(9881/31250)⟩, ⟨15,12,false,(391247/1000000)⟩, ⟨15,13,true,(233277/250000)⟩, ⟨16,5,false,(10257/12500)⟩, ⟨16,12,true,(350549/1000000)⟩, ⟨16,13,true,(958603/1000000)⟩, ⟨17,4,false,(833453/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨18,3,true,(160191/200000)⟩, ⟨18,11,false,(185563/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor19.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor19 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR hBQS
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hkept111 := retain_endpoints hstate110 retainChecked111
  have hstate111 := replayWithCorners_sound hs hx hr hkept111 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hkept115 := retain_endpoints hstate114 retainChecked115
  have hstate115 := replayWithCorners_sound hs hx hr hkept115 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hkept119 := retain_endpoints hstate118 retainChecked119
  have hstate119 := replayWithCorners_sound hs hx hr hkept119 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hkept121 := retain_endpoints hstate120 retainChecked121
  have hstate121 := replayWithCorners_sound hs hx hr hkept121 checked121
  exact coordinate_false p hbox hs hstate121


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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRppmpmppmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBPR hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmppmmm
