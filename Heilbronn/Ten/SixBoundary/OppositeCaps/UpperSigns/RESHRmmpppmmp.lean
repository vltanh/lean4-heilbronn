module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESHBoundsRmmppp

/-! The scalar contradiction of the RE/SH route Rmmpppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpppmmp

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

open UpperSigns.RE_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (6,9,2) true, Bracket.fact (6,8,5) true, Bracket.fact (7,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (3,7,9) false, Bracket.fact (6,0,8) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-13999136133/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-18452023077/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((4852618167/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((60133948641/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-108916002013/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-66496541547/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-53161527083/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((6837457371/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-60727259073/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((91189/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((14215802981/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht11 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb20 := (Bracket.fact (8,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (4,1,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (9,3,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨169, false, (32330835566/61279296875)⟩, ⟨589, false, (669597682797/1000000000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨148, false, (178966710533/250000000000)⟩, ⟨458, false, (47347074973/125000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨349, false, (12589411207/15625000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨89, false, (218733/250000)⟩, ⟨19, false, (51434433739/125000000000)⟩, ⟨58, false, (218733/250000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (86942015501/200000000000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (327672421301/1000000000000)⟩, ⟨249, true, (386463912789/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (18452023077/100000000000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (1,6,9) true (32330835566/61279296875) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((32330835566/61279296875))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (669597682797/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((669597682797/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (825212458953/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((825212458953/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (166129968361/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((166129968361/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (27055378927/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((27055378927/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (178966710533/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((178966710533/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (47347074973/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((47347074973/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (113057984499/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((113057984499/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (11618/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((11618/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (867571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((867571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (12589411207/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12589411207/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (54839494713/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((54839494713/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (206839507189/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((206839507189/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875981/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875981/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (11618/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((11618/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (218733/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((218733/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (51434433739/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((51434433739/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (218733/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((218733/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (325280997743/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((325280997743/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (418888077819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((418888077819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (206923610987/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((206923610987/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (393401350097/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((393401350097/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (867571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((867571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (273408197/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((273408197/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (798780791/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((798780791/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (4199907/19531250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((4199907/19531250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (86942015501/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-86942015501/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (132429/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-132429/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (327672421301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-327672421301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (386463912789/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-386463912789/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (91819364747/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-91819364747/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (18452023077/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-18452023077/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (53091/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-53091/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (14206378709/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-14206378709/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(1,[135, 568]), (-1,[356, 158]), (-1,[358, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(1,[27, 479]), (-1,[47, 279]), (-1,[79, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 9 3 5 1 8
def clause : Clause := [[(1,[135, 89]), (-1,[158, 39]), (-1,[138, 59]), (-1,[358, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(-1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 7 3 5 1 8
def clause : Clause := [[(1,[135, 278]), (-1,[158, 237]), (-1,[138, 257]), (-1,[358, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 5 1 8 9
def clause : Clause := [[(-1,[158, 279]), (1,[189, 257]), (-1,[589, 127]), (-1,[159, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 4 5 1 7
def clause : Clause := [[(-1,[145, 279]), (-1,[157, 249]), (-1,[147, 259]), (1,[457, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 5 1 6 7
def clause : Clause := [[(-1,[156, 279]), (-1,[167, 259]), (1,[567, 129]), (-1,[157, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 1 6 8 9
def clause : Clause := [[(1,[168, 359]), (-1,[689, 135]), (-1,[189, 356]), (-1,[169, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(1,[27, 149]), (-1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(-1,[34, 689]), (1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(-1,[235, 168]), (1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(-1,[135, 689]), (1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(1,[135, 789]), (-1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 8 9 0 4 1 6
def clause : Clause := [[(-1,[14, 689]), (-1,[146, 89]), (1,[16, 489]), (-1,[46, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 5 1 6 7
def clause : Clause := [[(-1,[156, 789]), (-1,[167, 589]), (1,[567, 189]), (-1,[157, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (1,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (0,7,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 7 3 5 1 8
def clause : Clause := [[(1,[135, 78]), (-1,[158, 37]), (-1,[138, 57]), (-1,[358, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 9 2 3 5 1
def clause : Clause := [[(-1,[235, 19]), (-1,[135, 29]), (1,[125, 39]), (-1,[123, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 5 2 1 8 9
def clause : Clause := [[(-1,[128, 359]), (-1,[189, 235]), (1,[289, 135]), (-1,[129, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 5 1 6 7 8
def clause : Clause := [[(-1,[167, 358]), (-1,[678, 135]), (-1,[178, 356]), (1,[168, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 6 4 5 7 8
def clause : Clause := [[(-1,[457, 368]), (1,[578, 346]), (-1,[478, 356]), (-1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 7 0 4 1 6
def clause : Clause := [[(-1,[14, 367]), (-1,[146, 37]), (1,[16, 347]), (-1,[46, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(-1,[356, 148]), (1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 1 3 5 6 9
def clause : Clause := [[(-1,[356, 149]), (1,[569, 134]), (-1,[369, 145]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 6 0 2 8 9
def clause : Clause := [[(-1,[28, 469]), (-1,[289, 46]), (1,[89, 246]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 1 3 6 8 9
def clause : Clause := [[(-1,[368, 159]), (-1,[689, 135]), (-1,[389, 156]), (1,[369, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 5 7 0 2 3 9
def clause : Clause := [[(-1,[23, 579]), (-1,[239, 57]), (1,[39, 257]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(1,[125, 789]), (-1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [[(1,[23]), (1,[39]), (-1,[29]), (-1,[239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨4,0,2,6,7⟩
def clause : Clause := [[(-1,[24, 467]), (-1,[46, 247]), (1,[47, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 4 1 0 3 6 7
def clause : Clause := [[(-1,[36, 147]), (-1,[367, 14]), (1,[67, 134]), (-1,[37, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 4 1 2 3 8 9
def clause : Clause := [[(-1,[238, 149]), (-1,[389, 124]), (1,[289, 134]), (-1,[239, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 4 7 2 3 5 8
def clause : Clause := [[(-1,[235, 478]), (-1,[358, 247]), (1,[258, 347]), (-1,[238, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 6 9 2 5 1 8
def clause : Clause := [[(-1,[125, 689]), (1,[158, 269]), (-1,[128, 569]), (-1,[258, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,3,5,7,8⟩
def clause : Clause := [[(-1,[356, 678]), (1,[367, 568]), (-1,[368, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨8,5,1,6,7⟩
def clause : Clause := [[(-1,[158, 678]), (-1,[568, 178]), (1,[578, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 4 7 3 5 6 8
def clause : Clause := [[(-1,[356, 478]), (1,[568, 347]), (-1,[368, 457]), (-1,[358, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.2
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 7 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,7,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (7,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (7,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 75, 54], ⟨39, true, (9263/25000)⟩⟩, ⟨.polynomial 1, [6, 49, 34], ⟨479, false, (88777/250000)⟩⟩, ⟨.polynomial 2, [5, 45, 41], ⟨168, false, (453213/1000000)⟩⟩, ⟨.polynomial 3, [96, 85, 93, 92, 26], ⟨24, true, (21719/125000)⟩⟩, ⟨.polynomial 4, [97, 85, 96, 92, 31], ⟨13, true, (117869/1000000)⟩⟩, ⟨.polynomial 5, [98, 64, 0, 79, 30], ⟨123, true, (112299/1000000)⟩⟩, ⟨.polynomial 6, [0, 63, 79, 65, 22], ⟨138, true, (6303/62500)⟩⟩, ⟨.polynomial 7, [65, 48, 64, 50, 17], ⟨568, true, (104301/1000000)⟩⟩]
def state0 : List Endpoint := [⟨568, true, (104301/1000000)⟩, ⟨138, true, (6303/62500)⟩, ⟨123, true, (112299/1000000)⟩, ⟨13, true, (117869/1000000)⟩, ⟨24, true, (21719/125000)⟩, ⟨168, false, (453213/1000000)⟩, ⟨479, false, (88777/250000)⟩, ⟨39, true, (9263/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 50, 74, 56, 16], ⟨127, true, (129437/1000000)⟩⟩, ⟨.polynomial 9, [71, 51, 68, 57, 17], ⟨137, true, (46423/250000)⟩⟩, ⟨.polynomial 10, [58, 51, 57, 52, 18], ⟨178, true, (6403/40000)⟩⟩, ⟨.polynomial 11, [54, 40, 3, 45, 8], ⟨569, true, (121459/1000000)⟩⟩, ⟨.polynomial 12, [95, 76, 87, 81, 10], ⟨27, true, (29227/200000)⟩⟩, ⟨.polynomial 13, [73, 54, 6, 64, 19], ⟨358, true, (5163/50000)⟩⟩, ⟨.polynomial 14, [104, 64, 93, 81, 35], ⟨259, true, (159673/1000000)⟩⟩, ⟨.polynomial 15, [97, 79, 90, 82, 13], ⟨29, true, (56593/200000)⟩⟩]
def state1 : List Endpoint := [⟨29, true, (56593/200000)⟩, ⟨259, true, (159673/1000000)⟩, ⟨358, true, (5163/50000)⟩, ⟨27, true, (29227/200000)⟩, ⟨569, true, (121459/1000000)⟩, ⟨178, true, (6403/40000)⟩, ⟨137, true, (46423/250000)⟩, ⟨127, true, (129437/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [98, 80, 91, 83, 42], ⟨479, true, (2297/12500)⟩⟩, ⟨.polynomial 16, [91, 101, 75, 13, 82, 106, 39], ⟨236, true, (49659/500000)⟩⟩, ⟨.polynomial 17, [83, 100, 6, 14, 3, 102, 40], ⟨269, true, (29129/200000)⟩⟩, ⟨.polynomial 18, [60, 18, 12, 98, 5, 96, 29], ⟨89, true, (84973/250000)⟩⟩, ⟨.polynomial 19, [62, 93, 9, 94, 58, 14, 23], ⟨237, true, (102569/1000000)⟩⟩, ⟨.polynomial 20, [109, 85, 77, 8, 100, 0, 44], ⟨257, true, (71743/500000)⟩⟩, ⟨.polynomial 21, [63, 1, 15, 0, 8, 13, 32], ⟨278, true, (114133/1000000)⟩⟩, ⟨.polynomial 22, [64, 87, 59, 14, 63, 0, 23], ⟨257, true, (161259/1000000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (161259/1000000)⟩, ⟨278, true, (114133/1000000)⟩, ⟨257, true, (71743/500000)⟩, ⟨237, true, (102569/1000000)⟩, ⟨89, true, (84973/250000)⟩, ⟨269, true, (29129/200000)⟩, ⟨236, true, (49659/500000)⟩, ⟨479, true, (2297/12500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [77, 88, 66, 91, 72, 9, 36], ⟨457, true, (139931/1000000)⟩⟩, ⟨.polynomial 24, [68, 89, 60, 10, 67, 6, 37], ⟨567, true, (24773/250000)⟩⟩, ⟨.polynomial 25, [55, 85, 58, 84, 60, 12, 35], ⟨168, true, (40111/250000)⟩⟩, ⟨.polynomial 26, [91, 112, 102, 98, 11, 75, 32], ⟨27, true, (175489/1000000)⟩⟩, ⟨.polynomial 27, [58, 113, 103, 77, 104, 76, 33], ⟨67, true, (111887/1000000)⟩⟩, ⟨.polynomial 28, [25, 17, 111, 94, 13, 81, 43], ⟨56, true, (31953/250000)⟩⟩, ⟨.polynomial 29, [89, 61, 23, 4, 16, 65, 33], ⟨367, true, (101959/1000000)⟩⟩, ⟨.polynomial 30, [120, 60, 113, 86, 30, 76, 42], ⟨68, true, (77833/500000)⟩⟩]
def state3 : List Endpoint := [⟨68, true, (77833/500000)⟩, ⟨367, true, (101959/1000000)⟩, ⟨56, true, (31953/250000)⟩, ⟨67, true, (111887/1000000)⟩, ⟨27, true, (175489/1000000)⟩, ⟨168, true, (40111/250000)⟩, ⟨567, true, (24773/250000)⟩, ⟨457, true, (139931/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [106, 5, 98, 87, 26, 24, 42], ⟨268, true, (50111/500000)⟩⟩, ⟨.polynomial 32, [92, 62, 26, 21, 19, 67, 36], ⟨369, true, (127967/1000000)⟩⟩, ⟨.polynomial 33, [127, 71, 108, 109, 122, 98, 61], ⟨379, true, (32851/250000)⟩⟩, ⟨.polynomial 34, [76, 0, 28, 72, 21, 68, 45], ⟨789, true, (63497/500000)⟩⟩, ⟨.polynomial 35, [121, 65, 85, 16, 120, 68, 40], ⟨16, true, (6283/50000)⟩⟩, ⟨.polynomial 36, [80, 1, 72, 73, 79, 66, 37], ⟨567, true, (6343/62500)⟩⟩, ⟨.polynomial 37, [10, 113, 102], ⟨29, true, (361489/1000000)⟩⟩, ⟨.polynomial 38, [123, 2, 88], ⟨14, true, (15583/50000)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (15583/50000)⟩, ⟨29, true, (361489/1000000)⟩, ⟨567, true, (6343/62500)⟩, ⟨16, true, (6283/50000)⟩, ⟨789, true, (63497/500000)⟩, ⟨379, true, (32851/250000)⟩, ⟨369, true, (127967/1000000)⟩, ⟨268, true, (50111/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨14, true, (15583/50000)⟩, ⟨29, true, (361489/1000000)⟩, ⟨567, true, (6343/62500)⟩, ⟨789, true, (63497/500000)⟩, ⟨379, true, (32851/250000)⟩, ⟨369, true, (127967/1000000)⟩, ⟨268, true, (50111/500000)⟩, ⟨68, true, (77833/500000)⟩, ⟨367, true, (101959/1000000)⟩, ⟨56, true, (31953/250000)⟩, ⟨67, true, (111887/1000000)⟩, ⟨27, true, (175489/1000000)⟩, ⟨168, true, (40111/250000)⟩, ⟨457, true, (139931/1000000)⟩, ⟨257, true, (161259/1000000)⟩, ⟨236, true, (49659/500000)⟩, ⟨479, true, (2297/12500)⟩, ⟨358, true, (5163/50000)⟩, ⟨569, true, (121459/1000000)⟩, ⟨137, true, (46423/250000)⟩, ⟨127, true, (129437/1000000)⟩, ⟨568, true, (104301/1000000)⟩, ⟨138, true, (6303/62500)⟩, ⟨123, true, (112299/1000000)⟩, ⟨24, true, (21719/125000)⟩, ⟨169, false, (32330835566/61279296875)⟩, ⟨589, false, (669597682797/1000000000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨148, false, (178966710533/250000000000)⟩, ⟨458, false, (47347074973/125000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨89, false, (218733/250000)⟩, ⟨19, false, (51434433739/125000000000)⟩, ⟨58, false, (218733/250000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 22, 23, 26, 28, 30, 31, 32, 33, 34, 36, 41, 42, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 75, 77, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 98, 99, 100, 101, 103, 104, 105, 108, 110, 111, 112, 113, 115, 117, 118, 119, 120, 121, 122, 124, 126, 128, 129, 131, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [86, 10, 61], ⟨47, true, (297887/1000000)⟩⟩, ⟨.polynomial 40, [11, 80, 53], ⟨69, true, (297887/1000000)⟩⟩, ⟨.polynomial 41, [17, 75, 69], ⟨235, true, (142659/500000)⟩⟩, ⟨.polynomial 42, [17, 23, 61], ⟨125, true, (23981/62500)⟩⟩, ⟨.polynomial 43, [77, 10, 25], ⟨258, true, (297523/1000000)⟩⟩, ⟨.polynomial 44, [75, 13, 66], ⟨347, true, (287959/1000000)⟩⟩, ⟨.polynomial 45, [39, 25, 64], ⟨357, false, (588879/1000000)⟩⟩, ⟨.polynomial 46, [74, 12, 25], ⟨359, true, (171213/500000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (171213/500000)⟩, ⟨357, false, (588879/1000000)⟩, ⟨347, true, (287959/1000000)⟩, ⟨258, true, (297523/1000000)⟩, ⟨125, true, (23981/62500)⟩, ⟨235, true, (142659/500000)⟩, ⟨69, true, (297887/1000000)⟩, ⟨47, true, (297887/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [27, 12, 61], ⟨139, true, (25631/62500)⟩⟩, ⟨.polynomial 48, [22, 71, 67], ⟨145, true, (325931/1000000)⟩⟩, ⟨.polynomial 49, [73, 70, 22], ⟨148, true, (86611/250000)⟩⟩, ⟨.polynomial 50, [73, 27, 64], ⟨149, true, (2311/6250)⟩⟩, ⟨.polynomial 51, [70, 14, 66], ⟨156, true, (4492/15625)⟩⟩, ⟨.polynomial 52, [34, 31, 64], ⟨589, true, (7969/25000)⟩⟩, ⟨.polynomial 53, [5, 39], ⟨136, true, (99297/500000)⟩⟩, ⟨.polynomial 54, [99], ⟨13, true, (279/1000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨136, true, (99297/500000)⟩, ⟨589, true, (7969/25000)⟩, ⟨156, true, (4492/15625)⟩, ⟨149, true, (2311/6250)⟩, ⟨148, true, (86611/250000)⟩, ⟨145, true, (325931/1000000)⟩, ⟨139, true, (25631/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [6], ⟨134, false, (674069/1000000)⟩⟩, ⟨.polynomial 56, [85], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,3, true⟩, [66, 90, 97, 29, 109, 63], ⟨37, false, (530337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [67, 91, 98, 30, 43, 62], ⟨47, false, (65407/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [64, 86, 29, 106, 110, 94, 15], ⟨268, true, (60283/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,8, false⟩, [65, 87, 30, 107, 108, 90, 38], ⟨368, true, (47191/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [2, 83, 32, 108, 111, 16], ⟨346, true, (50839/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [3, 84, 33, 109, 108, 39], ⟨469, true, (156007/1000000)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (156007/1000000)⟩, ⟨346, true, (50839/500000)⟩, ⟨368, true, (47191/500000)⟩, ⟨268, true, (60283/500000)⟩, ⟨47, false, (65407/125000)⟩, ⟨37, false, (530337/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (674069/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 5,9, false⟩, [4, 85, 34, 110, 106, 88, 79], ⟨569, true, (63029/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [68, 1, 23, 111, 67, 57, 81], ⟨156, false, (537701/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 47, 33, 35, 117, 23, 104], ⟨236, true, (7951/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [64, 93, 100, 102, 38, 26, 110], ⟨67, true, (131733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [65, 94, 101, 103, 100, 44, 83], ⟨679, true, (6577/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [63, 82, 101, 49, 26, 97, 21], ⟨357, true, (368103/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [64, 83, 102, 50, 3, 15, 35], ⟨367, true, (139497/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [65, 84, 103, 51, 108, 21, 95], ⟨457, true, (41011/250000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (41011/250000)⟩, ⟨367, true, (139497/1000000)⟩, ⟨357, true, (368103/1000000)⟩, ⟨679, true, (6577/62500)⟩, ⟨67, true, (131733/1000000)⟩, ⟨236, true, (7951/62500)⟩, ⟨156, false, (537701/1000000)⟩, ⟨569, true, (63029/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [66, 85, 104, 52, 105, 19, 7], ⟨567, true, (26757/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [67, 86, 105, 53, 28, 90, 19], ⟨578, true, (92443/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [68, 87, 106, 54, 13, 46, 85], ⟨678, true, (13639/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [68, 22, 20, 102, 52, 92], ⟨568, true, (108611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,1, true⟩, [29, 3, 5, 103, 20, 120, 117], ⟨16, true, (179317/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [30, 4, 6, 104, 106, 102, 96], ⟨468, true, (61187/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [70, 96, 100, 6, 127, 126, 22], ⟨37, true, (321287/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [71, 97, 101, 7, 39, 123], ⟨17, true, (97173/1000000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (97173/1000000)⟩, ⟨37, true, (321287/1000000)⟩, ⟨468, true, (61187/500000)⟩, ⟨16, true, (179317/1000000)⟩, ⟨568, true, (108611/1000000)⟩, ⟨678, true, (13639/125000)⟩, ⟨578, true, (92443/250000)⟩, ⟨567, true, (26757/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨17, true, (97173/1000000)⟩, ⟨37, true, (321287/1000000)⟩, ⟨468, true, (61187/500000)⟩, ⟨16, true, (179317/1000000)⟩, ⟨568, true, (108611/1000000)⟩, ⟨678, true, (13639/125000)⟩, ⟨578, true, (92443/250000)⟩, ⟨567, true, (26757/200000)⟩, ⟨457, true, (41011/250000)⟩, ⟨357, true, (368103/1000000)⟩, ⟨679, true, (6577/62500)⟩, ⟨67, true, (131733/1000000)⟩, ⟨236, true, (7951/62500)⟩, ⟨156, false, (537701/1000000)⟩, ⟨469, true, (156007/1000000)⟩, ⟨346, true, (50839/500000)⟩, ⟨368, true, (47191/500000)⟩, ⟨268, true, (60283/500000)⟩, ⟨37, false, (530337/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (674069/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨589, true, (7969/25000)⟩, ⟨149, true, (2311/6250)⟩, ⟨148, true, (86611/250000)⟩, ⟨139, true, (25631/62500)⟩, ⟨125, true, (23981/62500)⟩, ⟨235, true, (142659/500000)⟩, ⟨29, true, (361489/1000000)⟩, ⟨789, true, (63497/500000)⟩, ⟨379, true, (32851/250000)⟩, ⟨369, true, (127967/1000000)⟩, ⟨257, true, (161259/1000000)⟩, ⟨358, true, (5163/50000)⟩, ⟨137, true, (46423/250000)⟩, ⟨138, true, (6303/62500)⟩, ⟨123, true, (112299/1000000)⟩, ⟨589, false, (669597682797/1000000000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨148, false, (178966710533/250000000000)⟩, ⟨458, false, (47347074973/125000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨89, false, (218733/250000)⟩, ⟨19, false, (51434433739/125000000000)⟩, ⟨58, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 29, 31, 36, 37, 41, 43, 44, 45, 54, 57, 59, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 116, 118, 119, 120, 122, 123, 125, 126, 127, 128, 129, 131] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [43, 66, 68, 8, 79, 26], ⟨127, true, (69327/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [44, 67, 69, 9, 20, 21], ⟨347, false, (25131/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [45, 68, 70, 10, 78, 46], ⟨357, false, (140081/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [46, 69, 71, 11, 45, 44], ⟨478, false, (271319/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [47, 70, 72, 12, 74, 44], ⟨479, false, (69553/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [48, 71, 73, 13, 76, 43], ⟨578, false, (538389/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [49, 72, 74, 14, 30, 71], ⟨178, true, (171171/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,9, false⟩, [3, 12, 9, 74, 77, 70, 29], ⟨569, true, (131691/1000000)⟩⟩]
def state10 : List Endpoint := [⟨569, true, (131691/1000000)⟩, ⟨178, true, (171171/1000000)⟩, ⟨578, false, (538389/1000000)⟩, ⟨479, false, (69553/200000)⟩, ⟨478, false, (271319/500000)⟩, ⟨357, false, (140081/250000)⟩, ⟨347, false, (25131/50000)⟩, ⟨127, true, (69327/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [21, 70, 15, 74, 35, 44, 20], ⟨237, true, (36201/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [22, 71, 16, 75, 42, 44, 25], ⟨378, true, (48763/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [48, 3, 16, 76, 48], ⟨178, false, (362441/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [5, 16, 15, 18, 38, 2, 91], ⟨236, true, (71213/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [6, 17, 16, 19, 86, 46, 47], ⟨136, true, (119087/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [7, 18, 17, 20, 78, 6], ⟨168, true, (175179/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 3,7, true⟩, [51, 74, 6, 18, 23, 4, 44], ⟨367, true, (140601/1000000)⟩⟩, ⟨.polynomial 57, [16, 70], ⟨78, true, (5059/20000)⟩⟩]
def state11 : List Endpoint := [⟨78, true, (5059/20000)⟩, ⟨367, true, (140601/1000000)⟩, ⟨168, true, (175179/1000000)⟩, ⟨136, true, (119087/500000)⟩, ⟨236, true, (71213/500000)⟩, ⟨178, false, (362441/1000000)⟩, ⟨378, true, (48763/500000)⟩, ⟨237, true, (36201/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 0, [17, 97, 46], ⟨39, true, (545691/1000000)⟩⟩, ⟨.polynomial 58, [103, 20, 86], ⟨14, true, (365317/1000000)⟩⟩, ⟨.polynomial 59, [104, 29, 85], ⟨47, true, (317733/1000000)⟩⟩, ⟨.polynomial 60, [103, 19, 85], ⟨15, true, (283173/1000000)⟩⟩, ⟨.polynomial 61, [4, 101, 49], ⟨89, true, (29559/62500)⟩⟩, ⟨.polynomial 62, [9, 99, 94], ⟨235, true, (164213/500000)⟩⟩, ⟨.polynomial 63, [54, 21, 88], ⟨125, true, (392913/1000000)⟩⟩, ⟨.polynomial 64, [101, 40, 27], ⟨258, true, (322177/1000000)⟩⟩]
def state12 : List Endpoint := [⟨258, true, (322177/1000000)⟩, ⟨125, true, (392913/1000000)⟩, ⟨235, true, (164213/500000)⟩, ⟨89, true, (29559/62500)⟩, ⟨15, true, (283173/1000000)⟩, ⟨47, true, (317733/1000000)⟩, ⟨14, true, (365317/1000000)⟩, ⟨39, true, (545691/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [23, 101, 85], ⟨129, true, (162327/500000)⟩⟩, ⟨.polynomial 66, [40, 56, 39], ⟨349, true, (96413/250000)⟩⟩, ⟨.polynomial 67, [99, 57, 18], ⟨359, true, (176329/500000)⟩⟩, ⟨.polynomial 68, [35, 95, 93], ⟨145, true, (87511/250000)⟩⟩, ⟨.polynomial 69, [97, 30, 14], ⟨148, true, (390553/1000000)⟩⟩, ⟨.polynomial 70, [96, 31, 34], ⟨478, true, (162243/500000)⟩⟩, ⟨.polynomial 71, [96, 37, 92], ⟨156, true, (63957/200000)⟩⟩, ⟨.polynomial 72, [93, 92, 41], ⟨169, true, (9101/31250)⟩⟩]
def state13 : List Endpoint := [⟨169, true, (9101/31250)⟩, ⟨156, true, (63957/200000)⟩, ⟨478, true, (162243/500000)⟩, ⟨148, true, (390553/1000000)⟩, ⟨145, true, (87511/250000)⟩, ⟨359, true, (176329/500000)⟩, ⟨349, true, (96413/250000)⟩, ⟨129, true, (162327/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [25, 93, 61], ⟨189, true, (78233/200000)⟩⟩, ⟨.polynomial 3, [123, 118, 61, 122, 87], ⟨24, true, (50517/250000)⟩⟩, ⟨.polynomial 74, [124, 13, 62, 121, 88], ⟨28, true, (93757/1000000)⟩⟩, ⟨.polynomial 5, [125, 109, 56, 13, 91], ⟨123, true, (180011/1000000)⟩⟩, ⟨.polynomial 75, [126, 9, 19, 14, 92], ⟨239, true, (244379/1000000)⟩⟩, ⟨.polynomial 6, [1, 70, 117, 111, 86], ⟨138, true, (111801/1000000)⟩⟩, ⟨.polynomial 76, [114, 0, 113, 112, 58], ⟨358, true, (58857/500000)⟩⟩, ⟨.polynomial 77, [114, 64, 13, 1, 59], ⟨389, true, (3767/31250)⟩⟩]
def state14 : List Endpoint := [⟨389, true, (3767/31250)⟩, ⟨358, true, (58857/500000)⟩, ⟨138, true, (111801/1000000)⟩, ⟨239, true, (244379/1000000)⟩, ⟨123, true, (180011/1000000)⟩, ⟨28, true, (93757/1000000)⟩, ⟨24, true, (50517/250000)⟩, ⟨189, true, (78233/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨389, true, (3767/31250)⟩, ⟨358, true, (58857/500000)⟩, ⟨138, true, (111801/1000000)⟩, ⟨239, true, (244379/1000000)⟩, ⟨123, true, (180011/1000000)⟩, ⟨28, true, (93757/1000000)⟩, ⟨24, true, (50517/250000)⟩, ⟨189, true, (78233/200000)⟩, ⟨169, true, (9101/31250)⟩, ⟨156, true, (63957/200000)⟩, ⟨478, true, (162243/500000)⟩, ⟨148, true, (390553/1000000)⟩, ⟨145, true, (87511/250000)⟩, ⟨359, true, (176329/500000)⟩, ⟨129, true, (162327/500000)⟩, ⟨258, true, (322177/1000000)⟩, ⟨125, true, (392913/1000000)⟩, ⟨235, true, (164213/500000)⟩, ⟨15, true, (283173/1000000)⟩, ⟨47, true, (317733/1000000)⟩, ⟨14, true, (365317/1000000)⟩, ⟨367, true, (140601/1000000)⟩, ⟨136, true, (119087/500000)⟩, ⟨236, true, (71213/500000)⟩, ⟨178, false, (362441/1000000)⟩, ⟨578, false, (538389/1000000)⟩, ⟨479, false, (69553/200000)⟩, ⟨357, false, (140081/250000)⟩, ⟨347, false, (25131/50000)⟩, ⟨37, true, (321287/1000000)⟩, ⟨468, true, (61187/500000)⟩, ⟨678, true, (13639/125000)⟩, ⟨578, true, (92443/250000)⟩, ⟨357, true, (368103/1000000)⟩, ⟨679, true, (6577/62500)⟩, ⟨469, true, (156007/1000000)⟩, ⟨368, true, (47191/500000)⟩, ⟨37, false, (530337/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (674069/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (2311/6250)⟩, ⟨29, true, (361489/1000000)⟩, ⟨369, true, (127967/1000000)⟩, ⟨137, true, (46423/250000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨89, false, (218733/250000)⟩, ⟨19, false, (51434433739/125000000000)⟩, ⟨58, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 25, 27, 28, 29, 34, 35, 37, 38, 41, 42, 45, 46, 49, 50, 54, 56, 58, 59, 60, 61, 63, 68, 71, 74, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [92, 10, 19, 78, 28], ⟨48, true, (242219/1000000)⟩⟩, ⟨.polynomial 79, [41, 70, 19, 3, 50], ⟨18, true, (259673/1000000)⟩⟩, ⟨.polynomial 80, [22, 72, 20, 74, 50], ⟨17, true, (106687/1000000)⟩⟩, ⟨.polynomial 8, [85, 73, 19, 75, 51], ⟨127, true, (14017/100000)⟩⟩, ⟨.polynomial 10, [76, 73, 15, 74, 52], ⟨178, true, (178427/1000000)⟩⟩, ⟨.polynomial 81, [77, 37, 15, 75, 29], ⟨457, true, (89071/500000)⟩⟩, ⟨.polynomial 82, [22, 96, 75, 99, 21, 46, 66], ⟨128, true, (5503/25000)⟩⟩, ⟨.polynomial 83, [76, 36, 9, 94, 8, 4, 56], ⟨78, true, (70867/250000)⟩⟩]
def state15 : List Endpoint := [⟨78, true, (70867/250000)⟩, ⟨128, true, (5503/25000)⟩, ⟨457, true, (89071/500000)⟩, ⟨178, true, (178427/1000000)⟩, ⟨127, true, (14017/100000)⟩, ⟨17, true, (106687/1000000)⟩, ⟨18, true, (259673/1000000)⟩, ⟨48, true, (242219/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [25, 93, 85, 50, 12, 94, 67], ⟨125, true, (400679/1000000)⟩⟩, ⟨.polynomial 19, [79, 92, 4, 26, 41, 13, 54], ⟨237, true, (81077/500000)⟩⟩, ⟨.polynomial 85, [3, 23, 17, 27, 24, 11, 59], ⟨289, true, (70401/250000)⟩⟩, ⟨.polynomial 86, [77, 12, 42, 88, 6, 87, 38], ⟨168, true, (92147/500000)⟩⟩, ⟨.polynomial 87, [6, 48, 22, 88, 86, 33, 37], ⟨346, true, (111567/1000000)⟩⟩, ⟨.polynomial 88, [33, 34, 86, 42, 102, 57, 41], ⟨16, true, (97999/500000)⟩⟩, ⟨.polynomial 26, [94, 34, 98, 96, 56, 86, 61], ⟨27, true, (10191/50000)⟩⟩, ⟨.polynomial 89, [38, 87, 36, 97, 5, 88, 54], ⟨267, true, (137783/1000000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (137783/1000000)⟩, ⟨27, true, (10191/50000)⟩, ⟨16, true, (97999/500000)⟩, ⟨346, true, (111567/1000000)⟩, ⟨168, true, (92147/500000)⟩, ⟨289, true, (70401/250000)⟩, ⟨237, true, (81077/500000)⟩, ⟨125, true, (400679/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 90, [92, 88, 37, 28, 49, 89, 55], ⟨567, true, (136631/1000000)⟩⟩, ⟨.polynomial 91, [93, 28, 53, 29, 18, 90, 56], ⟨568, true, (119137/1000000)⟩⟩, ⟨.polynomial 92, [94, 59, 61, 30, 31, 91, 57], ⟨569, true, (166123/1000000)⟩⟩, ⟨.polynomial 93, [24, 54, 8, 108, 61, 49, 74], ⟨246, true, (9721/100000)⟩⟩, ⟨.polynomial 94, [56, 88, 84, 97, 20, 29, 65], ⟨369, true, (67781/500000)⟩⟩, ⟨.polynomial 28, [27, 2, 109, 102, 63, 96, 73], ⟨56, true, (75189/500000)⟩⟩, ⟨.polynomial 95, [115, 89, 25, 109, 64, 55, 81], ⟨257, true, (99337/500000)⟩⟩, ⟨.polynomial 96, [115, 89, 43, 44, 63, 94, 62], ⟨67, true, (153893/1000000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (153893/1000000)⟩, ⟨257, true, (99337/500000)⟩, ⟨56, true, (75189/500000)⟩, ⟨369, true, (67781/500000)⟩, ⟨246, true, (9721/100000)⟩, ⟨569, true, (166123/1000000)⟩, ⟨568, true, (119137/1000000)⟩, ⟨567, true, (136631/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 97, [116, 55, 43, 60, 53, 54, 52], ⟨68, true, (12473/62500)⟩⟩, ⟨.polynomial 31, [42, 13, 16, 61, 29, 7, 74], ⟨268, true, (69037/500000)⟩⟩, ⟨.polynomial 98, [43, 34, 17, 5, 30, 7, 75], ⟨269, true, (51831/250000)⟩⟩, ⟨.polynomial 32, [104, 91, 29, 8, 28, 35, 72], ⟨369, true, (71131/500000)⟩⟩, ⟨.polynomial 33, [121, 95, 45, 112, 119, 108, 90], ⟨379, true, (138597/1000000)⟩⟩, ⟨.polynomial 99, [98, 109, 22, 96, 44, 94, 80], ⟨789, true, (138967/1000000)⟩⟩, ⟨.polynomial 100, [93, 72, 89], ⟨239, false, (681241/1000000)⟩⟩, ⟨.polynomial 37, [16, 115, 111], ⟨29, true, (19491/50000)⟩⟩]
def state18 : List Endpoint := [⟨29, true, (19491/50000)⟩, ⟨239, false, (681241/1000000)⟩, ⟨789, true, (138967/1000000)⟩, ⟨379, true, (138597/1000000)⟩, ⟨369, true, (71131/500000)⟩, ⟨269, true, (51831/250000)⟩, ⟨268, true, (69037/500000)⟩, ⟨68, true, (12473/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨29, true, (19491/50000)⟩, ⟨239, false, (681241/1000000)⟩, ⟨789, true, (138967/1000000)⟩, ⟨379, true, (138597/1000000)⟩, ⟨369, true, (71131/500000)⟩, ⟨269, true, (51831/250000)⟩, ⟨268, true, (69037/500000)⟩, ⟨68, true, (12473/62500)⟩, ⟨67, true, (153893/1000000)⟩, ⟨257, true, (99337/500000)⟩, ⟨56, true, (75189/500000)⟩, ⟨246, true, (9721/100000)⟩, ⟨569, true, (166123/1000000)⟩, ⟨568, true, (119137/1000000)⟩, ⟨567, true, (136631/1000000)⟩, ⟨267, true, (137783/1000000)⟩, ⟨27, true, (10191/50000)⟩, ⟨16, true, (97999/500000)⟩, ⟨346, true, (111567/1000000)⟩, ⟨168, true, (92147/500000)⟩, ⟨237, true, (81077/500000)⟩, ⟨78, true, (70867/250000)⟩, ⟨128, true, (5503/25000)⟩, ⟨457, true, (89071/500000)⟩, ⟨127, true, (14017/100000)⟩, ⟨17, true, (106687/1000000)⟩, ⟨18, true, (259673/1000000)⟩, ⟨48, true, (242219/1000000)⟩, ⟨389, true, (3767/31250)⟩, ⟨358, true, (58857/500000)⟩, ⟨138, true, (111801/1000000)⟩, ⟨123, true, (180011/1000000)⟩, ⟨24, true, (50517/250000)⟩, ⟨478, true, (162243/500000)⟩, ⟨235, true, (164213/500000)⟩, ⟨367, true, (140601/1000000)⟩, ⟨136, true, (119087/500000)⟩, ⟨479, false, (69553/200000)⟩, ⟨357, false, (140081/250000)⟩, ⟨347, false, (25131/50000)⟩, ⟨37, true, (321287/1000000)⟩, ⟨468, true, (61187/500000)⟩, ⟨679, true, (6577/62500)⟩, ⟨469, true, (156007/1000000)⟩, ⟨37, false, (530337/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨137, true, (46423/250000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨89, false, (218733/250000)⟩, ⟨19, false, (51434433739/125000000000)⟩, ⟨58, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 38, 42, 49, 53, 54, 58, 59, 60, 61, 62, 66, 67, 69, 70, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 101, [40, 83, 3], ⟨39, true, (138221/250000)⟩⟩, ⟨.polynomial 38, [87, 18, 73], ⟨14, true, (190999/500000)⟩⟩, ⟨.polynomial 102, [86, 27, 71], ⟨15, true, (292687/1000000)⟩⟩, ⟨.polynomial 40, [11, 86, 45], ⟨69, true, (2817/8000)⟩⟩, ⟨.polynomial 103, [25, 87, 6], ⟨89, true, (103087/200000)⟩⟩, ⟨.polynomial 104, [16, 20, 75], ⟨247, true, (327993/1000000)⟩⟩, ⟨.polynomial 105, [17, 11, 49], ⟨249, true, (460541/1000000)⟩⟩, ⟨.polynomial 42, [16, 31, 76], ⟨125, true, (107961/250000)⟩⟩]
def state19 : List Endpoint := [⟨125, true, (107961/250000)⟩, ⟨249, true, (460541/1000000)⟩, ⟨247, true, (327993/1000000)⟩, ⟨89, true, (103087/200000)⟩, ⟨69, true, (2817/8000)⟩, ⟨15, true, (292687/1000000)⟩, ⟨14, true, (190999/500000)⟩, ⟨39, true, (138221/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [88, 14, 21], ⟨258, true, (350211/1000000)⟩⟩, ⟨.polynomial 106, [33, 88, 74], ⟨129, true, (32617/100000)⟩⟩, ⟨.polynomial 107, [28, 46, 82], ⟨134, true, (442741/1000000)⟩⟩, ⟨.polynomial 44, [29, 46, 81], ⟨347, true, (21573/62500)⟩⟩, ⟨.polynomial 108, [51, 15, 49], ⟨349, false, (177947/250000)⟩⟩, ⟨.polynomial 46, [88, 17, 25], ⟨359, true, (80277/200000)⟩⟩, ⟨.polynomial 48, [37, 85, 83], ⟨145, true, (182071/500000)⟩⟩, ⟨.polynomial 49, [87, 56, 34], ⟨148, true, (99917/250000)⟩⟩]
def state20 : List Endpoint := [⟨148, true, (99917/250000)⟩, ⟨145, true, (182071/500000)⟩, ⟨359, true, (80277/200000)⟩, ⟨349, false, (177947/250000)⟩, ⟨347, true, (21573/62500)⟩, ⟨134, true, (442741/1000000)⟩, ⟨129, true, (32617/100000)⟩, ⟨258, true, (350211/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 51, [85, 30, 82], ⟨156, true, (322631/1000000)⟩⟩, ⟨.polynomial 52, [30, 29, 81], ⟨589, true, (18913/50000)⟩⟩, ⟨.polynomial 54, [15], ⟨13, true, (292687/1000000)⟩⟩, ⟨.polynomial 55, [4], ⟨134, false, (317929/500000)⟩⟩, ⟨.polynomial 55, [9], ⟨145, false, (557259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [82, 100, 104, 37, 53, 79], ⟨47, false, (12961/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [83, 101, 105, 38, 107, 15], ⟨479, true, (98179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [84, 102, 106, 39, 30, 29, 87], ⟨678, true, (11879/100000)⟩⟩]
def state21 : List Endpoint := [⟨678, true, (11879/100000)⟩, ⟨479, true, (98179/500000)⟩, ⟨47, false, (12961/25000)⟩, ⟨145, false, (557259/1000000)⟩, ⟨134, false, (317929/500000)⟩, ⟨13, true, (292687/1000000)⟩, ⟨589, true, (18913/50000)⟩, ⟨156, true, (322631/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [2, 94, 32, 110, 113, 12], ⟨346, true, (22577/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [3, 95, 33, 111, 110, 2], ⟨469, true, (39929/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 1,9, false⟩, [84, 0, 22, 112, 82, 75], ⟨169, false, (456327/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 40, 34, 37, 117, 61, 109], ⟨236, true, (146699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [81, 102, 108, 39, 110, 105, 57], ⟨368, true, (96481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [82, 103, 109, 40, 108, 6, 96], ⟨679, true, (10693/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [81, 95, 109, 54, 64, 106, 16], ⟨357, true, (40907/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [82, 96, 110, 55, 3, 67, 35], ⟨367, true, (159279/1000000)⟩⟩]
def state22 : List Endpoint := [⟨367, true, (159279/1000000)⟩, ⟨357, true, (40907/100000)⟩, ⟨679, true, (10693/100000)⟩, ⟨368, true, (96481/1000000)⟩, ⟨236, true, (146699/1000000)⟩, ⟨169, false, (456327/1000000)⟩, ⟨469, true, (39929/250000)⟩, ⟨346, true, (22577/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [83, 97, 111, 56, 112, 15, 44], ⟨567, true, (18829/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [84, 98, 112, 57, 24, 101, 15], ⟨578, true, (207841/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [73, 104, 2, 9, 15, 32, 59], ⟨16, true, (57087/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [22, 9, 39, 10, 55, 29, 114], ⟨267, true, (38871/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [86, 105, 82, 5, 114, 21], ⟨457, true, (185893/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [75, 4, 5, 112, 114, 110, 70], ⟨468, true, (6571/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [17, 107, 109, 1, 36, 35], ⟨17, true, (112597/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [18, 108, 110, 2, 120, 31], ⟨127, true, (148687/1000000)⟩⟩]
def state23 : List Endpoint := [⟨127, true, (148687/1000000)⟩, ⟨17, true, (112597/1000000)⟩, ⟨468, true, (6571/50000)⟩, ⟨457, true, (185893/1000000)⟩, ⟨267, true, (38871/250000)⟩, ⟨16, true, (57087/250000)⟩, ⟨578, true, (207841/500000)⟩, ⟨567, true, (18829/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨127, true, (148687/1000000)⟩, ⟨17, true, (112597/1000000)⟩, ⟨468, true, (6571/50000)⟩, ⟨457, true, (185893/1000000)⟩, ⟨267, true, (38871/250000)⟩, ⟨16, true, (57087/250000)⟩, ⟨578, true, (207841/500000)⟩, ⟨567, true, (18829/125000)⟩, ⟨367, true, (159279/1000000)⟩, ⟨357, true, (40907/100000)⟩, ⟨679, true, (10693/100000)⟩, ⟨368, true, (96481/1000000)⟩, ⟨169, false, (456327/1000000)⟩, ⟨469, true, (39929/250000)⟩, ⟨346, true, (22577/200000)⟩, ⟨678, true, (11879/100000)⟩, ⟨479, true, (98179/500000)⟩, ⟨47, false, (12961/25000)⟩, ⟨145, false, (557259/1000000)⟩, ⟨134, false, (317929/500000)⟩, ⟨13, true, (292687/1000000)⟩, ⟨148, true, (99917/250000)⟩, ⟨145, true, (182071/500000)⟩, ⟨359, true, (80277/200000)⟩, ⟨349, false, (177947/250000)⟩, ⟨134, true, (442741/1000000)⟩, ⟨129, true, (32617/100000)⟩, ⟨258, true, (350211/1000000)⟩, ⟨89, true, (103087/200000)⟩, ⟨39, true, (138221/250000)⟩, ⟨29, true, (19491/50000)⟩, ⟨239, false, (681241/1000000)⟩, ⟨789, true, (138967/1000000)⟩, ⟨379, true, (138597/1000000)⟩, ⟨369, true, (71131/500000)⟩, ⟨257, true, (99337/500000)⟩, ⟨246, true, (9721/100000)⟩, ⟨568, true, (119137/1000000)⟩, ⟨128, true, (5503/25000)⟩, ⟨18, true, (259673/1000000)⟩, ⟨48, true, (242219/1000000)⟩, ⟨389, true, (3767/31250)⟩, ⟨358, true, (58857/500000)⟩, ⟨138, true, (111801/1000000)⟩, ⟨123, true, (180011/1000000)⟩, ⟨235, true, (164213/500000)⟩, ⟨37, false, (530337/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨235, false, (11618/15625)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 29, 30, 31, 35, 39, 40, 41, 42, 43, 44, 49, 51, 53, 62, 66, 67, 68, 69, 70, 71, 74, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [18, 66, 68, 3, 47, 19], ⟨347, false, (118673/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [19, 67, 69, 4, 75, 52], ⟨357, false, (69487/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [20, 68, 70, 5, 27, 74], ⟨137, true, (47427/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [21, 69, 71, 6, 21], ⟨457, false, (371259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [22, 70, 72, 7, 74, 52], ⟨578, false, (33391/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [23, 71, 73, 8, 26, 70], ⟨178, true, (4563/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [56, 69, 22, 74, 91, 26, 35], ⟨37, true, (20839/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [57, 70, 23, 75, 47, 46, 35], ⟨78, true, (29551/100000)⟩⟩]
def state24 : List Endpoint := [⟨78, true, (29551/100000)⟩, ⟨37, true, (20839/62500)⟩, ⟨178, true, (4563/25000)⟩, ⟨578, false, (33391/62500)⟩, ⟨457, false, (371259/1000000)⟩, ⟨137, true, (47427/250000)⟩, ⟨357, false, (69487/125000)⟩, ⟨347, false, (118673/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [57, 70, 21, 10, 85, 46, 34], ⟨126, true, (137269/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [57, 3, 15, 75, 54, 53, 87], ⟨237, true, (188901/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 4,5, false⟩, [58, 4, 16, 76, 32, 80], ⟨457, true, (193909/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [59, 5, 17, 77, 59], ⟨178, false, (316531/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [7, 27, 49, 19, 96, 5, 95], ⟨36, true, (243981/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [8, 28, 50, 20, 58, 3, 91], ⟨236, true, (166731/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [9, 29, 51, 21, 86, 11, 57], ⟨136, true, (258623/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [10, 30, 52, 22, 80, 9], ⟨168, true, (195009/1000000)⟩⟩]
def state25 : List Endpoint := [⟨168, true, (195009/1000000)⟩, ⟨136, true, (258623/1000000)⟩, ⟨236, true, (166731/1000000)⟩, ⟨36, true, (243981/1000000)⟩, ⟨178, false, (316531/1000000)⟩, ⟨457, true, (193909/1000000)⟩, ⟨237, true, (188901/1000000)⟩, ⟨126, true, (137269/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [28, 26, 79, 80, 59, 27, 57], ⟨378, true, (52487/500000)⟩⟩, ⟨.polynomial 0, [10, 96, 50], ⟨39, true, (565021/1000000)⟩⟩, ⟨.polynomial 58, [100, 23, 87], ⟨14, true, (103587/250000)⟩⟩, ⟨.polynomial 60, [99, 20, 85], ⟨15, true, (298597/1000000)⟩⟩, ⟨.polynomial 61, [12, 99, 52], ⟨89, true, (527477/1000000)⟩⟩, ⟨.polynomial 62, [7, 97, 92], ⟨235, true, (352731/1000000)⟩⟩, ⟨.polynomial 109, [58, 13, 91], ⟨124, true, (116187/250000)⟩⟩, ⟨.polynomial 110, [59, 27, 90], ⟨247, true, (172847/500000)⟩⟩]
def state26 : List Endpoint := [⟨247, true, (172847/500000)⟩, ⟨124, true, (116187/250000)⟩, ⟨235, true, (352731/1000000)⟩, ⟨89, true, (527477/1000000)⟩, ⟨15, true, (298597/1000000)⟩, ⟨14, true, (103587/250000)⟩, ⟨39, true, (565021/1000000)⟩, ⟨378, true, (52487/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 63, [59, 24, 90], ⟨125, true, (440361/1000000)⟩⟩, ⟨.polynomial 111, [39, 33, 92], ⟨347, true, (91291/250000)⟩⟩, ⟨.polynomial 66, [40, 60, 39], ⟨349, true, (414863/1000000)⟩⟩, ⟨.polynomial 112, [24, 60, 90], ⟨139, true, (84261/200000)⟩⟩, ⟨.polynomial 68, [17, 96, 94], ⟨145, true, (379909/1000000)⟩⟩, ⟨.polynomial 69, [98, 31, 13], ⟨148, true, (419429/1000000)⟩⟩, ⟨.polynomial 1, [98, 46, 93], ⟨149, true, (191179/500000)⟩⟩, ⟨.polynomial 70, [98, 33, 46], ⟨478, true, (34321/100000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (34321/100000)⟩, ⟨149, true, (191179/500000)⟩, ⟨148, true, (419429/1000000)⟩, ⟨145, true, (379909/1000000)⟩, ⟨139, true, (84261/200000)⟩, ⟨349, true, (414863/1000000)⟩, ⟨347, true, (91291/250000)⟩, ⟨125, true, (440361/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨478, true, (34321/100000)⟩, ⟨149, true, (191179/500000)⟩, ⟨148, true, (419429/1000000)⟩, ⟨145, true, (379909/1000000)⟩, ⟨139, true, (84261/200000)⟩, ⟨349, true, (414863/1000000)⟩, ⟨347, true, (91291/250000)⟩, ⟨125, true, (440361/1000000)⟩, ⟨247, true, (172847/500000)⟩, ⟨124, true, (116187/250000)⟩, ⟨235, true, (352731/1000000)⟩, ⟨89, true, (527477/1000000)⟩, ⟨15, true, (298597/1000000)⟩, ⟨14, true, (103587/250000)⟩, ⟨39, true, (565021/1000000)⟩, ⟨378, true, (52487/500000)⟩, ⟨136, true, (258623/1000000)⟩, ⟨236, true, (166731/1000000)⟩, ⟨36, true, (243981/1000000)⟩, ⟨178, false, (316531/1000000)⟩, ⟨37, true, (20839/62500)⟩, ⟨578, false, (33391/62500)⟩, ⟨457, false, (371259/1000000)⟩, ⟨357, false, (69487/125000)⟩, ⟨347, false, (118673/250000)⟩, ⟨468, true, (6571/50000)⟩, ⟨267, true, (38871/250000)⟩, ⟨578, true, (207841/500000)⟩, ⟨367, true, (159279/1000000)⟩, ⟨357, true, (40907/100000)⟩, ⟨679, true, (10693/100000)⟩, ⟨368, true, (96481/1000000)⟩, ⟨469, true, (39929/250000)⟩, ⟨678, true, (11879/100000)⟩, ⟨47, false, (12961/25000)⟩, ⟨145, false, (557259/1000000)⟩, ⟨134, false, (317929/500000)⟩, ⟨13, true, (292687/1000000)⟩, ⟨359, true, (80277/200000)⟩, ⟨349, false, (177947/250000)⟩, ⟨258, true, (350211/1000000)⟩, ⟨29, true, (19491/50000)⟩, ⟨239, false, (681241/1000000)⟩, ⟨379, true, (138597/1000000)⟩, ⟨369, true, (71131/500000)⟩, ⟨389, true, (3767/31250)⟩, ⟨358, true, (58857/500000)⟩, ⟨37, false, (530337/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨235, false, (11618/15625)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 25, 27, 28, 30, 31, 34, 36, 38, 40, 41, 42, 43, 45, 47, 49, 50, 51, 52, 55, 56, 59, 62, 63, 65, 66, 73, 74, 78, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 72, [62, 61, 30], ⟨169, true, (29293/100000)⟩⟩, ⟨.polynomial 3, [84, 79, 42, 83, 56], ⟨24, true, (211793/1000000)⟩⟩, ⟨.polynomial 74, [85, 13, 43, 82, 57], ⟨28, true, (103067/1000000)⟩⟩, ⟨.polynomial 5, [86, 73, 40, 13, 59], ⟨123, true, (12087/62500)⟩⟩, ⟨.polynomial 75, [87, 42, 18, 14, 60], ⟨239, true, (272749/1000000)⟩⟩, ⟨.polynomial 113, [88, 50, 19, 80, 47], ⟨38, true, (9359/100000)⟩⟩, ⟨.polynomial 6, [2, 52, 81, 76, 58], ⟨138, true, (58709/500000)⟩⟩, ⟨.polynomial 76, [79, 0, 78, 77, 43], ⟨358, true, (62979/500000)⟩⟩]
def state28 : List Endpoint := [⟨358, true, (62979/500000)⟩, ⟨138, true, (58709/500000)⟩, ⟨38, true, (9359/100000)⟩, ⟨239, true, (272749/1000000)⟩, ⟨123, true, (12087/62500)⟩, ⟨28, true, (103067/1000000)⟩, ⟨24, true, (211793/1000000)⟩, ⟨169, true, (29293/100000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 77, [79, 12, 13, 1, 44], ⟨389, true, (34557/250000)⟩⟩, ⟨.polynomial 114, [7, 74, 88, 17, 43], ⟨246, true, (25001/250000)⟩⟩, ⟨.polynomial 115, [80, 78, 2, 13, 58], ⟨345, true, (681/5000)⟩⟩, ⟨.polynomial 80, [24, 75, 23, 77, 46], ⟨17, true, (59491/500000)⟩⟩, ⟨.polynomial 8, [21, 76, 19, 78, 47], ⟨127, true, (37763/250000)⟩⟩, ⟨.polynomial 116, [90, 56, 89, 42, 60], ⟨579, true, (48019/500000)⟩⟩, ⟨.polynomial 117, [20, 78, 43, 80, 36], ⟨137, true, (24243/125000)⟩⟩, ⟨.polynomial 81, [81, 42, 15, 79, 34], ⟨457, true, (22297/100000)⟩⟩]
def state29 : List Endpoint := [⟨457, true, (22297/100000)⟩, ⟨137, true, (24243/125000)⟩, ⟨579, true, (48019/500000)⟩, ⟨127, true, (37763/250000)⟩, ⟨17, true, (59491/500000)⟩, ⟨345, true, (681/5000)⟩, ⟨246, true, (25001/250000)⟩, ⟨389, true, (34557/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 81, [82, 43, 16, 80, 38], ⟨178, true, (190101/1000000)⟩⟩, ⟨.polynomial 82, [24, 11, 80, 100, 57, 54, 73], ⟨128, true, (120023/500000)⟩⟩, ⟨.polynomial 118, [18, 35, 33, 8, 89, 44, 42], ⟨268, true, (86563/500000)⟩⟩, ⟨.polynomial 86, [81, 11, 52, 89, 2, 88, 42], ⟨168, true, (201177/1000000)⟩⟩, ⟨.polynomial 87, [4, 51, 20, 89, 88, 48, 41], ⟨346, true, (15967/125000)⟩⟩, ⟨.polynomial 26, [94, 34, 97, 30, 62, 87, 70], ⟨27, true, (27261/125000)⟩⟩, ⟨.polynomial 119, [40, 88, 50, 35, 42, 89, 58], ⟨67, true, (94121/500000)⟩⟩, ⟨.polynomial 120, [98, 24, 14, 32, 18, 25, 59], ⟨289, true, (168433/500000)⟩⟩]
def state30 : List Endpoint := [⟨289, true, (168433/500000)⟩, ⟨67, true, (94121/500000)⟩, ⟨27, true, (27261/125000)⟩, ⟨346, true, (15967/125000)⟩, ⟨168, true, (201177/1000000)⟩, ⟨268, true, (86563/500000)⟩, ⟨128, true, (120023/500000)⟩, ⟨178, true, (190101/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 90, [93, 90, 52, 27, 53, 91, 60], ⟨567, true, (168597/1000000)⟩⟩, ⟨.polynomial 91, [94, 27, 56, 28, 17, 92, 61], ⟨568, true, (34353/250000)⟩⟩, ⟨.polynomial 92, [95, 27, 70, 29, 64, 93, 62], ⟨569, true, (199627/1000000)⟩⟩, ⟨.polynomial 93, [24, 59, 3, 106, 68, 52, 80], ⟨246, true, (56587/500000)⟩⟩, ⟨.polynomial 121, [38, 28, 20, 36, 103, 12, 52], ⟨258, true, (195221/500000)⟩⟩, ⟨.polynomial 30, [111, 89, 107, 60, 43, 54, 68], ⟨68, true, (117757/500000)⟩⟩, ⟨.polynomial 122, [37, 90, 12, 3, 1, 29, 78], ⟨269, true, (123147/500000)⟩⟩, ⟨.polynomial 32, [101, 91, 24, 4, 23, 30, 79], ⟨369, true, (151329/1000000)⟩⟩]
def state31 : List Endpoint := [⟨369, true, (151329/1000000)⟩, ⟨269, true, (123147/500000)⟩, ⟨68, true, (117757/500000)⟩, ⟨258, true, (195221/500000)⟩, ⟨246, true, (56587/500000)⟩, ⟨569, true, (199627/1000000)⟩, ⟨568, true, (34353/250000)⟩, ⟨567, true, (168597/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨369, true, (151329/1000000)⟩, ⟨269, true, (123147/500000)⟩, ⟨68, true, (117757/500000)⟩, ⟨246, true, (56587/500000)⟩, ⟨569, true, (199627/1000000)⟩, ⟨568, true, (34353/250000)⟩, ⟨567, true, (168597/1000000)⟩, ⟨67, true, (94121/500000)⟩, ⟨27, true, (27261/125000)⟩, ⟨346, true, (15967/125000)⟩, ⟨168, true, (201177/1000000)⟩, ⟨268, true, (86563/500000)⟩, ⟨178, true, (190101/1000000)⟩, ⟨457, true, (22297/100000)⟩, ⟨137, true, (24243/125000)⟩, ⟨579, true, (48019/500000)⟩, ⟨127, true, (37763/250000)⟩, ⟨17, true, (59491/500000)⟩, ⟨345, true, (681/5000)⟩, ⟨389, true, (34557/250000)⟩, ⟨358, true, (62979/500000)⟩, ⟨239, true, (272749/1000000)⟩, ⟨24, true, (211793/1000000)⟩, ⟨478, true, (34321/100000)⟩, ⟨235, true, (352731/1000000)⟩, ⟨136, true, (258623/1000000)⟩, ⟨236, true, (166731/1000000)⟩, ⟨37, true, (20839/62500)⟩, ⟨357, false, (69487/125000)⟩, ⟨468, true, (6571/50000)⟩, ⟨578, true, (207841/500000)⟩, ⟨357, true, (40907/100000)⟩, ⟨469, true, (39929/250000)⟩, ⟨29, true, (19491/50000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 27, 30, 32, 42, 48, 49, 52, 55, 57, 59, 61, 64, 73, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [63, 15, 24, 57, 61, 54, 42], ⟨379, true, (8911/62500)⟩⟩, ⟨.polynomial 100, [44, 34, 40], ⟨239, false, (65291/100000)⟩⟩, ⟨.polynomial 101, [29, 59, 1], ⟨39, true, (569/1000)⟩⟩, ⟨.polynomial 102, [61, 20, 50], ⟨15, true, (152491/500000)⟩⟩, ⟨.polynomial 105, [7, 5, 36], ⟨249, true, (32449/62500)⟩⟩, ⟨.polynomial 43, [60, 16, 10], ⟨258, true, (201769/500000)⟩⟩, ⟨.polynomial 107, [15, 31, 56], ⟨134, true, (479359/1000000)⟩⟩, ⟨.polynomial 45, [38, 21, 54], ⟨135, true, (348007/500000)⟩⟩]
def state32 : List Endpoint := [⟨135, true, (348007/500000)⟩, ⟨134, true, (479359/1000000)⟩, ⟨258, true, (201769/500000)⟩, ⟨249, true, (32449/62500)⟩, ⟨15, true, (152491/500000)⟩, ⟨39, true, (569/1000)⟩, ⟨239, false, (65291/100000)⟩, ⟨379, true, (8911/62500)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [60, 8, 12], ⟨359, true, (110989/250000)⟩⟩, ⟨.polynomial 48, [22, 58, 56], ⟨145, true, (40897/100000)⟩⟩, ⟨.polynomial 49, [60, 39, 20], ⟨148, true, (425597/1000000)⟩⟩, ⟨.polynomial 51, [58, 17, 57], ⟨156, true, (354597/1000000)⟩⟩, ⟨.polynomial 123, [59, 42, 24], ⟨158, true, (698783/1000000)⟩⟩, ⟨.polynomial 52, [18, 17, 57], ⟨589, true, (430039/1000000)⟩⟩, ⟨.polynomial 54, [10], ⟨13, true, (152491/500000)⟩⟩, ⟨.polynomial 55, [5], ⟨134, false, (59103/100000)⟩⟩]
def state33 : List Endpoint := [⟨134, false, (59103/100000)⟩, ⟨13, true, (152491/500000)⟩, ⟨589, true, (430039/1000000)⟩, ⟨158, true, (698783/1000000)⟩, ⟨156, true, (354597/1000000)⟩, ⟨148, true, (425597/1000000)⟩, ⟨145, true, (40897/100000)⟩, ⟨359, true, (110989/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 55, [9], ⟨145, false, (520641/1000000)⟩⟩, ⟨.polynomial 56, [9], ⟨345, false, (151993/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [59, 72, 75, 26, 40, 56], ⟨47, false, (258393/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [60, 73, 76, 27, 16, 40], ⟨379, true, (3579/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [61, 74, 77, 28, 79, 15], ⟨479, true, (51583/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [62, 75, 78, 29, 23, 32, 65], ⟨678, true, (26173/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [3, 70, 29, 82, 81, 1], ⟨469, true, (81011/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [60, 0, 24, 26, 79, 76, 42], ⟨368, true, (98843/1000000)⟩⟩]
def state34 : List Endpoint := [⟨368, true, (98843/1000000)⟩, ⟨469, true, (81011/500000)⟩, ⟨678, true, (26173/200000)⟩, ⟨479, true, (51583/250000)⟩, ⟨379, true, (3579/25000)⟩, ⟨47, false, (258393/500000)⟩, ⟨345, false, (151993/500000)⟩, ⟨145, false, (520641/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨368, true, (98843/1000000)⟩, ⟨678, true, (26173/200000)⟩, ⟨479, true, (51583/250000)⟩, ⟨379, true, (3579/25000)⟩, ⟨345, false, (151993/500000)⟩, ⟨145, false, (520641/1000000)⟩, ⟨134, false, (59103/100000)⟩, ⟨13, true, (152491/500000)⟩, ⟨589, true, (430039/1000000)⟩, ⟨158, true, (698783/1000000)⟩, ⟨156, true, (354597/1000000)⟩, ⟨148, true, (425597/1000000)⟩, ⟨145, true, (40897/100000)⟩, ⟨359, true, (110989/250000)⟩, ⟨135, true, (348007/500000)⟩, ⟨134, true, (479359/1000000)⟩, ⟨258, true, (201769/500000)⟩, ⟨39, true, (569/1000)⟩, ⟨239, false, (65291/100000)⟩, ⟨369, true, (151329/1000000)⟩, ⟨567, true, (168597/1000000)⟩, ⟨346, true, (15967/125000)⟩, ⟨457, true, (22297/100000)⟩, ⟨127, true, (37763/250000)⟩, ⟨345, true, (681/5000)⟩, ⟨389, true, (34557/250000)⟩, ⟨358, true, (62979/500000)⟩, ⟨478, true, (34321/100000)⟩, ⟨235, true, (352731/1000000)⟩, ⟨136, true, (258623/1000000)⟩, ⟨236, true, (166731/1000000)⟩, ⟨357, false, (69487/125000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 30, 33, 37, 40, 42, 43, 44, 47, 48, 49, 50, 52, 58, 59, 60, 64, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 86, 87] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [34, 36, 45, 23, 28, 14, 13], ⟨357, true, (218037/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [35, 37, 46, 24, 31, 30, 20], ⟨367, true, (21517/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [36, 38, 47, 25, 18, 11, 10], ⟨578, true, (230453/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [9, 44, 32, 24, 9], ⟨136, false, (185147/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [35, 24, 2, 47, 48, 46, 31], ⟨468, true, (134859/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [10, 43, 45, 27, 9, 11], ⟨347, false, (54273/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [11, 44, 46, 28, 21, 20], ⟨137, true, (6561/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [12, 45, 47, 29, 28, 50, 3], ⟨367, false, (198577/1000000)⟩⟩]
def state35 : List Endpoint := [⟨367, false, (198577/1000000)⟩, ⟨137, true, (6561/31250)⟩, ⟨347, false, (54273/125000)⟩, ⟨468, true, (134859/1000000)⟩, ⟨136, false, (185147/500000)⟩, ⟨578, true, (230453/500000)⟩, ⟨367, true, (21517/125000)⟩, ⟨357, true, (218037/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [13, 46, 48, 30, 13], ⟨457, false, (334641/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [14, 47, 49, 31, 51, 41], ⟨578, false, (8028/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [15, 48, 50, 32, 21, 19], ⟨178, true, (200843/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [44, 47, 13, 51, 59, 18, 28], ⟨37, true, (4263/12500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 4,5, false⟩, [44, 1, 9, 50, 24, 54], ⟨457, true, (119451/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [45, 2, 10, 51, 45], ⟨178, false, (271307/1000000)⟩⟩, ⟨.polynomial 0, [2, 61, 17], ⟨39, true, (1443/2500)⟩⟩, ⟨.polynomial 124, [14, 8, 53], ⟨135, true, (369513/500000)⟩⟩]
def state36 : List Endpoint := [⟨135, true, (369513/500000)⟩, ⟨39, true, (1443/2500)⟩, ⟨178, false, (271307/1000000)⟩, ⟨457, true, (119451/500000)⟩, ⟨37, true, (4263/12500)⟩, ⟨178, true, (200843/1000000)⟩, ⟨578, false, (8028/15625)⟩, ⟨457, false, (334641/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨135, true, (369513/500000)⟩, ⟨39, true, (1443/2500)⟩, ⟨178, false, (271307/1000000)⟩, ⟨457, true, (119451/500000)⟩, ⟨178, true, (200843/1000000)⟩, ⟨578, false, (8028/15625)⟩, ⟨457, false, (334641/1000000)⟩, ⟨367, false, (198577/1000000)⟩, ⟨347, false, (54273/125000)⟩, ⟨468, true, (134859/1000000)⟩, ⟨136, false, (185147/500000)⟩, ⟨578, true, (230453/500000)⟩, ⟨367, true, (21517/125000)⟩, ⟨357, true, (218037/500000)⟩, ⟨368, true, (98843/1000000)⟩, ⟨678, true, (26173/200000)⟩, ⟨134, false, (59103/100000)⟩, ⟨13, true, (152491/500000)⟩, ⟨156, true, (354597/1000000)⟩, ⟨239, false, (65291/100000)⟩, ⟨345, true, (681/5000)⟩, ⟨389, true, (34557/250000)⟩, ⟨358, true, (62979/500000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 26, 34, 40, 41, 42, 48, 51, 53, 54, 55, 56, 57, 59, 60, 62, 65] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 68, [3, 28, 26], ⟨145, true, (212451/500000)⟩⟩, ⟨.polynomial 70, [28, 10, 16], ⟨478, true, (89681/250000)⟩⟩, ⟨.polynomial 125, [28, 13, 6], ⟨158, true, (754749/1000000)⟩⟩, ⟨.polynomial 113, [36, 24, 4, 35, 22], ⟨38, true, (20381/200000)⟩⟩, ⟨.polynomial 126, [21, 26, 0, 4, 28], ⟨138, true, (32771/250000)⟩⟩, ⟨.polynomial 76, [25, 0, 36, 5, 21], ⟨358, true, (29299/200000)⟩⟩, ⟨.polynomial 127, [36, 31, 18, 24, 16], ⟨567, true, (47049/250000)⟩⟩, ⟨.polynomial 128, [37, 22, 21, 0, 14], ⟨568, true, (38741/250000)⟩⟩]
def state37 : List Endpoint := [⟨568, true, (38741/250000)⟩, ⟨567, true, (47049/250000)⟩, ⟨358, true, (29299/200000)⟩, ⟨138, true, (32771/250000)⟩, ⟨38, true, (20381/200000)⟩, ⟨158, true, (754749/1000000)⟩, ⟨478, true, (89681/250000)⟩, ⟨145, true, (212451/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 81, [36, 19, 6, 34, 10], ⟨457, true, (70239/250000)⟩⟩, ⟨.polynomial 81, [37, 20, 7, 35, 15], ⟨178, true, (227783/1000000)⟩⟩, ⟨.polynomial 129, [7, 25, 2, 0, 15], ⟨168, true, (260939/1000000)⟩⟩, ⟨.polynomial 90, [41, 39, 23, 10, 24, 40, 27], ⟨567, true, (103501/500000)⟩⟩, ⟨.polynomial 130, [42, 10, 26, 3, 6, 39, 20], ⟨568, true, (6887/40000)⟩⟩, ⟨.polynomial 51, [39, 1, 38], ⟨156, true, (196501/500000)⟩⟩, ⟨.polynomial 131, [37, 1, 3], ⟨156, false, (392099/1000000)⟩⟩]
def state38 : List Endpoint := [⟨156, false, (392099/1000000)⟩, ⟨156, true, (196501/500000)⟩, ⟨568, true, (6887/40000)⟩, ⟨567, true, (103501/500000)⟩, ⟨168, true, (260939/1000000)⟩, ⟨178, true, (227783/1000000)⟩, ⟨457, true, (70239/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  exact false_of_endpoints (index := areaIndex (5,1,6))
    (l := 1) (u := 0) (low := (196501/500000)) (high := (392099/1000000))
    hstate38 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmmppp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpppmmp
