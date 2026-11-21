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

/-! The scalar contradiction of the RE/SH route Rmmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpppp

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

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (6,2,9) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,8,5) true, Bracket.fact (6,2,8) true, Bracket.fact (3,6,5) false, Bracket.fact (6,0,8) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨5, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central false, .hull 4, false, true⟩]) ht11 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb19 := (Bracket.fact (8,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (4,1,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  let tb22 := (Bracket.fact (6,3,9) false) :: (Bracket.fact (6,2,9) false) :: tb20
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyTrace_sound (steps := [(⟨6,0,2,8,9⟩, Bracket.fact (6,2,9) false), (⟨6,0,3,8,9⟩, Bracket.fact (6,3,9) false)]) ht20 (by decide +kernel)
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (669597682797/1000000000000)⟩, ⟨159, false, (2901531601/7812500000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨148, false, (178966710533/250000000000)⟩, ⟨458, false, (47347074973/125000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨138, false, (62772796943/100000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨358, false, (46909/100000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨235, false, (11618/15625)⟩, ⟨59, false, (1270619997/1953125000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨12, false, (204727290521/500000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (86942015501/200000000000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨129, true, (98291541439/1000000000000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨245, true, (2936701857/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (33904879777/100000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (33690447573/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (669597682797/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((669597682797/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (2901531601/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((2901531601/7812500000))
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
    cap_seed hs (3,1,8) false (62772796943/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((62772796943/100000000000))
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
    cap_seed hs (3,5,8) false (46909/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((46909/100000))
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
    cap_seed hs (2,1,9) false (54839494713/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((54839494713/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (11618/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((11618/15625))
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
    cap_seed hs (2,3,5) true (11618/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((11618/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (1270619997/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((1270619997/1953125000))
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
    cap_seed hs (0,2,1) true (204727290521/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((204727290521/500000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,1,9) false (98291541439/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-98291541439/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (91819364747/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-91819364747/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (2936701857/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-2936701857/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (33904879777/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-33904879777/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (33690447573/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-33690447573/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [[(-1,[125, 269]), (-1,[256, 129]), (1,[259, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(-1,[235, 156]), (1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,1,8⟩
def clause : Clause := [[(-1,[235, 158]), (-1,[125, 358]), (1,[258, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,1,6,8⟩
def clause : Clause := [[(1,[125, 568]), (-1,[256, 158]), (-1,[258, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(-1,[146, 259]), (-1,[169, 245]), (1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 4 6 7 8
def clause : Clause := [[(-1,[467, 258]), (-1,[678, 245]), (-1,[478, 256]), (1,[468, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 1 6 8 9
def clause : Clause := [[(1,[168, 259]), (-1,[689, 125]), (-1,[189, 256]), (-1,[169, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 1 2 3 8 9
def clause : Clause := [[(-1,[238, 159]), (-1,[389, 125]), (1,[289, 135]), (-1,[239, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 5 1 8
def clause : Clause := [[(-1,[125, 678]), (1,[158, 267]), (-1,[128, 567]), (-1,[258, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 9 2 5 1 8
def clause : Clause := [[(-1,[125, 689]), (1,[158, 269]), (-1,[128, 569]), (-1,[258, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(-1,[135, 689]), (1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 8 9 0 2 5 6
def clause : Clause := [[(-1,[25, 689]), (-1,[256, 89]), (-1,[56, 289]), (1,[26, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 8 9 0 4 1 6
def clause : Clause := [[(-1,[14, 689]), (-1,[146, 89]), (1,[16, 489]), (-1,[46, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 8 9 2 5 1 6
def clause : Clause := [[(-1,[125, 689]), (-1,[156, 289]), (1,[126, 589]), (-1,[256, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 8 9 3 5 1 6
def clause : Clause := [[(-1,[135, 689]), (-1,[156, 389]), (1,[136, 589]), (-1,[356, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (-1,[157, 489]), (-1,[147, 589]), (1,[457, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,2,3,5,8⟩
def clause : Clause := [[(-1,[123, 158]), (-1,[125, 138]), (1,[128, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (-1,[256, 136]), (1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [[(-1,[125, 348]), (-1,[158, 234]), (-1,[128, 345]), (1,[258, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 4 1 3 5 6 9
def clause : Clause := [[(-1,[356, 149]), (1,[569, 134]), (-1,[369, 145]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(-1,[235]), (-1,[256]), (1,[236]), (1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(1,[136]), (1,[368]), (-1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (-1,[268, 169]), (1,[269, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 6 4 5 1 8
def clause : Clause := [[(-1,[145, 268]), (1,[158, 246]), (-1,[148, 256]), (-1,[458, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 4 1 2 3 5 8
def clause : Clause := [[(-1,[235, 148]), (-1,[358, 124]), (1,[258, 134]), (-1,[238, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(1,[126]), (1,[268]), (-1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,3,5,1,8⟩
def clause : Clause := [[(1,[235, 128]), (-1,[123, 258]), (-1,[238, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,0,3,6,9⟩
def clause : Clause := [[(-1,[13, 169]), (1,[16, 139]), (-1,[19, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [[(-1,[256, 168]), (1,[126, 568]), (-1,[268, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(-1,[356, 168]), (1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (1,[69, 479]), (-1,[79, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (-1,[679, 245]), (-1,[479, 256]), (1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(-1,[356, 148]), (1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (-1,[38, 256]), (1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 5 6 2 3 1 8
def clause : Clause := [[(-1,[123, 568]), (-1,[138, 256]), (1,[128, 356]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,2,4,1,8⟩
def clause : Clause := [[(1,[245, 158]), (-1,[125, 458]), (-1,[258, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(-1,[135, 168]), (1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,5,1,7,8⟩
def clause : Clause := [[(-1,[156, 678]), (1,[567, 168]), (-1,[568, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨8,3,4,1,7⟩
def clause : Clause := [[(-1,[348, 178]), (-1,[138, 478]), (1,[378, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨8,5,1,6,7⟩
def clause : Clause := [[(-1,[158, 678]), (-1,[568, 178]), (1,[578, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨9,2,3,1,6⟩
def clause : Clause := [[(-1,[239, 169]), (-1,[129, 369]), (1,[269, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 3 5 1 6 8
def clause : Clause := [[(-1,[156, 238]), (-1,[168, 235]), (-1,[568, 123]), (1,[158, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(1,[136, 259]), (-1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 2 5 1 6 7 8
def clause : Clause := [[(-1,[167, 258]), (-1,[678, 125]), (-1,[178, 256]), (1,[168, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 2 5 1 6 7 9
def clause : Clause := [[(-1,[167, 259]), (-1,[679, 125]), (-1,[179, 256]), (1,[169, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(1,[678, 259]), (-1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 2 1 5 6 7 8
def clause : Clause := [[(-1,[567, 128]), (-1,[678, 125]), (1,[578, 126]), (-1,[568, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(1,[134, 278]), (-1,[148, 237]), (-1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 2 7 4 5 1 8
def clause : Clause := [[(-1,[145, 278]), (1,[158, 247]), (-1,[148, 257]), (-1,[458, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 3 5 1 6 7 8
def clause : Clause := [[(-1,[167, 358]), (-1,[678, 135]), (-1,[178, 356]), (1,[168, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 3 1 2 4 7 8
def clause : Clause := [[(-1,[247, 138]), (-1,[478, 123]), (1,[278, 134]), (-1,[248, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 3 1 5 6 7 8
def clause : Clause := [[(-1,[567, 138]), (-1,[678, 135]), (1,[578, 136]), (-1,[568, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 8 2 5 1 6
def clause : Clause := [[(1,[125, 368]), (-1,[156, 238]), (-1,[126, 358]), (-1,[256, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 4 1 2 5 6 8
def clause : Clause := [[(-1,[256, 148]), (1,[568, 124]), (-1,[268, 145]), (-1,[258, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 4 1 2 6 7 8
def clause : Clause := [[(1,[267, 148]), (-1,[678, 124]), (-1,[278, 146]), (-1,[268, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (1,[578, 134]), (-1,[378, 145]), (1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 4 1 3 6 7 8
def clause : Clause := [[(1,[367, 148]), (-1,[678, 134]), (-1,[378, 146]), (-1,[368, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 4 1 5 6 7 8
def clause : Clause := [[(1,[567, 148]), (-1,[678, 145]), (-1,[578, 146]), (-1,[568, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 4 6 2 3 1 8
def clause : Clause := [[(-1,[123, 468]), (-1,[138, 246]), (1,[128, 346]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 4 6 2 3 7 8
def clause : Clause := [[(-1,[237, 468]), (-1,[378, 246]), (1,[278, 346]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 4 7 2 3 5 6
def clause : Clause := [[(-1,[235, 467]), (1,[356, 247]), (-1,[256, 347]), (-1,[236, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 4 7 2 1 6 8
def clause : Clause := [[(1,[126, 478]), (-1,[168, 247]), (1,[268, 147]), (-1,[128, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 4 8 3 5 6 7
def clause : Clause := [[(-1,[356, 478]), (-1,[567, 348]), (-1,[367, 458]), (1,[357, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 56, 37], ⟨126, false, (455359/1000000)⟩⟩, ⟨.polynomial 1, [16, 55, 37], ⟨257, false, (641359/1000000)⟩⟩, ⟨.polynomial 2, [5, 39, 34], ⟨168, false, (453213/1000000)⟩⟩, ⟨.polynomial 3, [82, 72, 80, 78, 26], ⟨13, true, (117869/1000000)⟩⟩, ⟨.polynomial 4, [83, 61, 81, 65, 27], ⟨123, true, (22907/200000)⟩⟩, ⟨.polynomial 5, [19, 4, 61, 58, 62], ⟨269, false, (474701/1000000)⟩⟩, ⟨.polynomial 6, [85, 54, 81, 66, 25], ⟨235, true, (36873/250000)⟩⟩, ⟨.polynomial 7, [86, 54, 80, 67, 26], ⟨239, true, (101629/1000000)⟩⟩]
def state0 : List Endpoint := [⟨239, true, (101629/1000000)⟩, ⟨235, true, (36873/250000)⟩, ⟨269, false, (474701/1000000)⟩, ⟨123, true, (22907/200000)⟩, ⟨13, true, (117869/1000000)⟩, ⟨168, false, (453213/1000000)⟩, ⟨257, false, (641359/1000000)⟩, ⟨126, false, (455359/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 56, 68, 57, 24], ⟨138, true, (101127/1000000)⟩⟩, ⟨.polynomial 9, [2, 46, 65, 58, 24], ⟨356, true, (63873/500000)⟩⟩, ⟨.polynomial 10, [3, 45, 67, 58, 22], ⟨258, true, (192377/1000000)⟩⟩, ⟨.polynomial 11, [67, 46, 0, 48, 26], ⟨568, true, (71441/500000)⟩⟩, ⟨.polynomial 12, [70, 48, 69, 54, 20], ⟨127, true, (23713/125000)⟩⟩, ⟨.polynomial 13, [64, 49, 62, 55, 21], ⟨137, true, (46423/250000)⟩⟩, ⟨.polynomial 14, [51, 39, 2, 44, 11], ⟨569, true, (14521/100000)⟩⟩, ⟨.polynomial 15, [65, 50, 6, 60, 21], ⟨358, true, (1614/15625)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (1614/15625)⟩, ⟨569, true, (14521/100000)⟩, ⟨137, true, (46423/250000)⟩, ⟨127, true, (23713/125000)⟩, ⟨568, true, (71441/500000)⟩, ⟨258, true, (192377/1000000)⟩, ⟨356, true, (63873/500000)⟩, ⟨138, true, (101127/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 90, 51, 95, 5, 12, 36], ⟨128, true, (43731/250000)⟩⟩, ⟨.polynomial 17, [60, 72, 47, 76, 58, 73, 32], ⟨469, true, (63051/500000)⟩⟩, ⟨.polynomial 18, [58, 7, 45, 77, 57, 74, 16], ⟨468, true, (19121/200000)⟩⟩, ⟨.polynomial 19, [44, 76, 47, 75, 49, 8, 33], ⟨168, true, (193883/1000000)⟩⟩, ⟨.polynomial 20, [46, 92, 84, 63, 85, 62, 25], ⟨67, true, (111887/1000000)⟩⟩, ⟨.polynomial 21, [81, 55, 68, 78, 13, 56, 33], ⟨289, true, (165659/1000000)⟩⟩, ⟨.polynomial 22, [79, 49, 5, 55, 11, 53, 25], ⟨267, true, (59803/500000)⟩⟩, ⟨.polynomial 23, [72, 50, 14, 56, 7, 54, 26], ⟨367, true, (81/800)⟩⟩]
def state2 : List Endpoint := [⟨367, true, (81/800)⟩, ⟨267, true, (59803/500000)⟩, ⟨289, true, (165659/1000000)⟩, ⟨67, true, (111887/1000000)⟩, ⟨168, true, (193883/1000000)⟩, ⟨468, true, (19121/200000)⟩, ⟨469, true, (63051/500000)⟩, ⟨128, true, (43731/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81, 49, 7, 9, 13, 54, 27], ⟨269, true, (34807/200000)⟩⟩, ⟨.polynomial 25, [74, 50, 16, 10, 9, 55, 28], ⟨369, true, (130931/1000000)⟩⟩, ⟨.polynomial 26, [104, 51, 82, 89, 94, 4, 27], ⟨26, true, (6803/62500)⟩⟩, ⟨.polynomial 27, [99, 52, 70, 90, 98, 55, 31], ⟨16, true, (62771/500000)⟩⟩, ⟨.polynomial 28, [85, 53, 65, 6, 84, 56, 29], ⟨126, true, (51041/250000)⟩⟩, ⟨.polynomial 28, [86, 54, 66, 7, 85, 57, 28], ⟨589, true, (300219/1000000)⟩⟩, ⟨.polynomial 29, [79, 55, 67, 77, 20, 58, 31], ⟨136, true, (188367/1000000)⟩⟩, ⟨.polynomial 30, [77, 55, 67, 69, 73, 1, 31], ⟨457, true, (14459/125000)⟩⟩]
def state3 : List Endpoint := [⟨457, true, (14459/125000)⟩, ⟨136, true, (188367/1000000)⟩, ⟨589, true, (300219/1000000)⟩, ⟨126, true, (51041/250000)⟩, ⟨16, true, (62771/500000)⟩, ⟨26, true, (6803/62500)⟩, ⟨369, true, (130931/1000000)⟩, ⟨269, true, (34807/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [103, 4, 75], ⟨14, true, (155771/500000)⟩⟩, ⟨.polynomial 32, [12, 97, 59], ⟨69, true, (297887/1000000)⟩⟩, ⟨.polynomial 33, [90, 11, 67], ⟨257, true, (152803/500000)⟩⟩, ⟨.polynomial 34, [91, 10, 20], ⟨259, true, (82449/200000)⟩⟩, ⟨.polynomial 35, [26, 12, 69], ⟨357, true, (80499/250000)⟩⟩, ⟨.polynomial 36, [5, 79, 73], ⟨145, true, (37709/125000)⟩⟩, ⟨.polynomial 37, [81, 19, 18], ⟨148, true, (47811/125000)⟩⟩, ⟨.polynomial 38, [72, 27, 66], ⟨578, true, (164441/500000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (164441/500000)⟩, ⟨148, true, (47811/125000)⟩, ⟨145, true, (37709/125000)⟩, ⟨357, true, (80499/250000)⟩, ⟨259, true, (82449/200000)⟩, ⟨257, true, (152803/500000)⟩, ⟨69, true, (297887/1000000)⟩, ⟨14, true, (155771/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨578, true, (164441/500000)⟩, ⟨148, true, (47811/125000)⟩, ⟨145, true, (37709/125000)⟩, ⟨357, true, (80499/250000)⟩, ⟨259, true, (82449/200000)⟩, ⟨257, true, (152803/500000)⟩, ⟨69, true, (297887/1000000)⟩, ⟨14, true, (155771/500000)⟩, ⟨136, true, (188367/1000000)⟩, ⟨126, true, (51041/250000)⟩, ⟨26, true, (6803/62500)⟩, ⟨369, true, (130931/1000000)⟩, ⟨269, true, (34807/200000)⟩, ⟨367, true, (81/800)⟩, ⟨67, true, (111887/1000000)⟩, ⟨168, true, (193883/1000000)⟩, ⟨469, true, (63051/500000)⟩, ⟨128, true, (43731/250000)⟩, ⟨358, true, (1614/15625)⟩, ⟨137, true, (46423/250000)⟩, ⟨127, true, (23713/125000)⟩, ⟨568, true, (71441/500000)⟩, ⟨356, true, (63873/500000)⟩, ⟨138, true, (101127/1000000)⟩, ⟨235, true, (36873/250000)⟩, ⟨269, false, (474701/1000000)⟩, ⟨123, true, (22907/200000)⟩, ⟨126, false, (455359/1000000)⟩, ⟨159, false, (2901531601/7812500000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨148, false, (178966710533/250000000000)⟩, ⟨458, false, (47347074973/125000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨138, false, (62772796943/100000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨358, false, (46909/100000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨59, false, (1270619997/1953125000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨12, false, (204727290521/500000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (86942015501/200000000000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (2936701857/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 16, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 33, 34, 35, 39, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 80, 82, 83, 84, 85, 89, 90, 91, 92, 96, 97, 99, 100, 102, 104, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [53, 25], ⟨129, true, (4673/31250)⟩⟩, ⟨.polynomial 40, [79], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (87291/125000)⟩⟩, ⟨.polynomial 42, [68], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,9, false⟩, [51, 73, 81, 14, 49, 45], ⟨69, false, (270391/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [0, 55, 79, 19, 84, 21], ⟨479, true, (28207/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [46, 65, 15, 75, 51, 47, 81], ⟨69, false, (265997/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,9, false⟩, [47, 66, 16, 76, 46, 6], ⟨269, false, (15697/40000)⟩⟩]
def state5 : List Endpoint := [⟨269, false, (15697/40000)⟩, ⟨69, false, (265997/500000)⟩, ⟨479, true, (28207/200000)⟩, ⟨69, false, (270391/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (87291/125000)⟩, ⟨13, true, (279/1000)⟩, ⟨129, true, (4673/31250)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [48, 67, 17, 77, 81, 76, 75], ⟨346, true, (7057/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,1, false⟩, [49, 68, 18, 78, 35, 46], ⟨136, false, (109717/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,5, false⟩, [50, 69, 19, 79, 81, 12], ⟨456, true, (97289/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,9, false⟩, [51, 70, 20, 80, 15, 67], ⟨569, true, (14947/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [52, 70, 32, 17, 83, 14], ⟨457, true, (33139/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 1,9, false⟩, [52, 1, 25, 82, 51, 41], ⟨169, false, (438377/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [51, 73, 22, 36, 80, 78, 15], ⟨468, true, (217/1600)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [50, 3, 26, 37, 13, 93, 90], ⟨16, true, (81571/500000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (81571/500000)⟩, ⟨468, true, (217/1600)⟩, ⟨169, false, (438377/1000000)⟩, ⟨457, true, (33139/250000)⟩, ⟨569, true, (14947/100000)⟩, ⟨456, true, (97289/1000000)⟩, ⟨136, false, (109717/250000)⟩, ⟨346, true, (7057/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [49, 74, 77, 3, 23, 94], ⟨17, true, (48577/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [50, 75, 78, 4, 13, 14], ⟨347, false, (518897/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [51, 76, 79, 5, 86, 55], ⟨357, false, (140081/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [52, 77, 80, 6, 51, 50], ⟨478, false, (271319/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [53, 78, 81, 7, 84, 49], ⟨578, false, (538389/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [54, 79, 82, 8, 22, 78], ⟨178, true, (1771/10000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,5, true⟩, [2, 73, 7, 82, 90, 3, 40], ⟨356, false, (327863/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,8, false⟩, [3, 74, 8, 83, 87, 2], ⟨568, false, (337907/1000000)⟩⟩]
def state7 : List Endpoint := [⟨568, false, (337907/1000000)⟩, ⟨356, false, (327863/1000000)⟩, ⟨178, true, (1771/10000)⟩, ⟨578, false, (538389/1000000)⟩, ⟨478, false, (271319/500000)⟩, ⟨357, false, (140081/250000)⟩, ⟨347, false, (518897/1000000)⟩, ⟨17, true, (48577/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [53, 39, 45, 83, 48, 50, 96], ⟨236, true, (109531/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,8, true⟩, [54, 40, 46, 84, 61, 59], ⟨368, false, (15129/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [55, 4, 26, 84, 55], ⟨178, false, (403331/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,1, true⟩, [6, 78, 48, 82, 97, 47, 44], ⟨126, true, (26851/100000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [7, 79, 49, 83, 93, 47, 51], ⟨136, true, (11299/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 79, 81, 83, 31, 18, 92], ⟨457, true, (69089/500000)⟩⟩, ⟨.polynomial 43, [110, 14, 92], ⟨14, true, (174571/500000)⟩⟩, ⟨.polynomial 44, [107, 14, 89], ⟨15, true, (141577/500000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (141577/500000)⟩, ⟨14, true, (174571/500000)⟩, ⟨457, true, (69089/500000)⟩, ⟨136, true, (11299/50000)⟩, ⟨126, true, (26851/100000)⟩, ⟨178, false, (403331/1000000)⟩, ⟨368, false, (15129/40000)⟩, ⟨236, true, (109531/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨15, true, (141577/500000)⟩, ⟨14, true, (174571/500000)⟩, ⟨457, true, (69089/500000)⟩, ⟨136, true, (11299/50000)⟩, ⟨126, true, (26851/100000)⟩, ⟨178, false, (403331/1000000)⟩, ⟨368, false, (15129/40000)⟩, ⟨236, true, (109531/1000000)⟩, ⟨568, false, (337907/1000000)⟩, ⟨356, false, (327863/1000000)⟩, ⟨178, true, (1771/10000)⟩, ⟨357, false, (140081/250000)⟩, ⟨347, false, (518897/1000000)⟩, ⟨468, true, (217/1600)⟩, ⟨569, true, (14947/100000)⟩, ⟨136, false, (109717/250000)⟩, ⟨346, true, (7057/50000)⟩, ⟨269, false, (15697/40000)⟩, ⟨69, false, (265997/500000)⟩, ⟨479, true, (28207/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (87291/125000)⟩, ⟨13, true, (279/1000)⟩, ⟨578, true, (164441/500000)⟩, ⟨357, true, (80499/250000)⟩, ⟨69, true, (297887/1000000)⟩, ⟨369, true, (130931/1000000)⟩, ⟨269, true, (34807/200000)⟩, ⟨367, true, (81/800)⟩, ⟨168, true, (193883/1000000)⟩, ⟨358, true, (1614/15625)⟩, ⟨356, true, (63873/500000)⟩, ⟨235, true, (36873/250000)⟩, ⟨126, false, (455359/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨59, false, (1270619997/1953125000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨12, false, (204727290521/500000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (2936701857/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 20, 22, 23, 24, 25, 26, 28, 29, 30, 32, 35, 38, 43, 44, 45, 47, 50, 54, 56, 59, 61, 62, 65, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [39, 65, 4], ⟨156, false, (465849/1000000)⟩⟩, ⟨.polynomial 45, [66, 28, 15], ⟨259, true, (83301/200000)⟩⟩, ⟨.polynomial 46, [18, 5, 62], ⟨134, true, (11503/25000)⟩⟩, ⟨.polynomial 47, [34, 29, 17], ⟨359, true, (408147/1000000)⟩⟩, ⟨.polynomial 48, [6, 63, 60], ⟨145, true, (162089/500000)⟩⟩, ⟨.polynomial 49, [65, 18, 34], ⟨148, true, (105627/250000)⟩⟩, ⟨.polynomial 50, [65, 25, 57], ⟨149, true, (65407/200000)⟩⟩, ⟨.polynomial 51, [65, 20, 57], ⟨478, true, (2573/8000)⟩⟩]
def state9 : List Endpoint := [⟨478, true, (2573/8000)⟩, ⟨149, true, (65407/200000)⟩, ⟨148, true, (105627/250000)⟩, ⟨145, true, (162089/500000)⟩, ⟨359, true, (408147/1000000)⟩, ⟨134, true, (11503/25000)⟩, ⟨259, true, (83301/200000)⟩, ⟨156, false, (465849/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [18, 59, 55], ⟨189, true, (3631/10000)⟩⟩, ⟨.polynomial 4, [89, 75, 88, 41, 55], ⟨123, true, (24493/200000)⟩⟩, ⟨.polynomial 6, [90, 40, 87, 78, 52], ⟨235, true, (74963/500000)⟩⟩, ⟨.polynomial 53, [33, 41, 87, 73, 54], ⟨138, true, (26903/250000)⟩⟩, ⟨.polynomial 54, [76, 0, 75, 74, 33], ⟨358, true, (11283/100000)⟩⟩, ⟨.polynomial 9, [2, 70, 78, 75, 52], ⟨356, true, (128567/1000000)⟩⟩, ⟨.polynomial 10, [3, 69, 80, 1, 51], ⟨258, true, (210187/1000000)⟩⟩, ⟨.polynomial 11, [54, 23, 80, 70, 72], ⟨258, false, (77071/100000)⟩⟩]
def state10 : List Endpoint := [⟨258, false, (77071/100000)⟩, ⟨258, true, (210187/1000000)⟩, ⟨356, true, (128567/1000000)⟩, ⟨358, true, (11283/100000)⟩, ⟨138, true, (26903/250000)⟩, ⟨235, true, (74963/500000)⟩, ⟨123, true, (24493/200000)⟩, ⟨189, true, (3631/10000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [38, 73, 16, 19, 53], ⟨16, true, (163477/1000000)⟩⟩, ⟨.polynomial 56, [18, 73, 17, 76, 53], ⟨17, true, (104023/1000000)⟩⟩, ⟨.polynomial 57, [8, 73, 84, 6, 55], ⟨128, true, (92023/500000)⟩⟩, ⟨.polynomial 58, [85, 72, 23, 75, 18], ⟨127, true, (192151/1000000)⟩⟩, ⟨.polynomial 59, [53, 29, 85, 23, 77], ⟨236, false, (459783/1000000)⟩⟩, ⟨.polynomial 60, [80, 44, 13, 77, 26], ⟨457, true, (149993/1000000)⟩⟩, ⟨.polynomial 61, [90, 77, 3, 9, 6], ⟨138, true, (110687/1000000)⟩⟩, ⟨.polynomial 16, [89, 99, 78, 103, 8, 45, 66], ⟨128, true, (216381/1000000)⟩⟩]
def state11 : List Endpoint := [⟨128, true, (216381/1000000)⟩, ⟨138, true, (110687/1000000)⟩, ⟨457, true, (149993/1000000)⟩, ⟨236, false, (459783/1000000)⟩, ⟨127, true, (192151/1000000)⟩, ⟨128, true, (92023/500000)⟩, ⟨17, true, (104023/1000000)⟩, ⟨16, true, (163477/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [18, 13, 1, 91, 87, 90, 45], ⟨258, true, (212923/1000000)⟩⟩, ⟨.polynomial 17, [85, 23, 77, 92, 18, 90, 64], ⟨469, true, (73479/500000)⟩⟩, ⟨.polynomial 19, [74, 92, 17, 91, 78, 1, 64], ⟨168, true, (212111/1000000)⟩⟩, ⟨.polynomial 63, [91, 31, 22, 34, 24, 92, 64], ⟨246, true, (32809/250000)⟩⟩, ⟨.polynomial 64, [94, 91, 83, 97, 4, 92, 49], ⟨258, true, (225881/1000000)⟩⟩, ⟨.polynomial 20, [78, 30, 99, 89, 54, 88, 64], ⟨67, true, (31797/250000)⟩⟩, ⟨.polynomial 65, [16, 89, 58, 25, 54, 90, 51], ⟨567, true, (53503/500000)⟩⟩, ⟨.polynomial 66, [17, 24, 57, 26, 27, 91, 52], ⟨569, true, (35069/200000)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (35069/200000)⟩, ⟨567, true, (53503/500000)⟩, ⟨67, true, (31797/250000)⟩, ⟨258, true, (225881/1000000)⟩, ⟨246, true, (32809/250000)⟩, ⟨168, true, (212111/1000000)⟩, ⟨469, true, (73479/500000)⟩, ⟨258, true, (212923/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨569, true, (35069/200000)⟩, ⟨567, true, (53503/500000)⟩, ⟨67, true, (31797/250000)⟩, ⟨258, true, (225881/1000000)⟩, ⟨246, true, (32809/250000)⟩, ⟨168, true, (212111/1000000)⟩, ⟨469, true, (73479/500000)⟩, ⟨128, true, (216381/1000000)⟩, ⟨138, true, (110687/1000000)⟩, ⟨457, true, (149993/1000000)⟩, ⟨236, false, (459783/1000000)⟩, ⟨127, true, (192151/1000000)⟩, ⟨17, true, (104023/1000000)⟩, ⟨16, true, (163477/1000000)⟩, ⟨358, true, (11283/100000)⟩, ⟨235, true, (74963/500000)⟩, ⟨123, true, (24493/200000)⟩, ⟨478, true, (2573/8000)⟩, ⟨134, true, (11503/25000)⟩, ⟨126, true, (26851/100000)⟩, ⟨368, false, (15129/40000)⟩, ⟨356, false, (327863/1000000)⟩, ⟨357, false, (140081/250000)⟩, ⟨347, false, (518897/1000000)⟩, ⟨468, true, (217/1600)⟩, ⟨136, false, (109717/250000)⟩, ⟨269, false, (15697/40000)⟩, ⟨69, false, (265997/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨59, false, (1270619997/1953125000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨12, false, (204727290521/500000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (2936701857/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 19, 21, 22, 24, 29, 36, 38, 41, 43, 44, 45, 47, 49, 50, 52, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [58, 43, 7, 1, 3, 46, 29], ⟨267, true, (131727/1000000)⟩⟩, ⟨.polynomial 23, [55, 44, 9, 2, 15, 47, 30], ⟨367, true, (105281/1000000)⟩⟩, ⟨.polynomial 24, [60, 43, 9, 2, 5, 47, 31], ⟨269, true, (200559/1000000)⟩⟩, ⟨.polynomial 25, [57, 44, 11, 3, 17, 48, 32], ⟨369, true, (139879/1000000)⟩⟩, ⟨.polynomial 31, [71, 17, 56], ⟨14, true, (349477/1000000)⟩⟩, ⟨.polynomial 67, [69, 17, 54], ⟨15, true, (290023/1000000)⟩⟩, ⟨.polynomial 68, [16, 63, 27], ⟨235, false, (347323/500000)⟩⟩, ⟨.polynomial 69, [11, 26, 59], ⟨124, true, (246373/500000)⟩⟩]
def state13 : List Endpoint := [⟨124, true, (246373/500000)⟩, ⟨235, false, (347323/500000)⟩, ⟨15, true, (290023/1000000)⟩, ⟨14, true, (349477/1000000)⟩, ⟨369, true, (139879/1000000)⟩, ⟨269, true, (200559/1000000)⟩, ⟨367, true, (105281/1000000)⟩, ⟨267, true, (131727/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [65, 7, 9], ⟨257, true, (331733/1000000)⟩⟩, ⟨.polynomial 34, [66, 6, 9], ⟨259, true, (58613/125000)⟩⟩, ⟨.polynomial 70, [35, 30, 15], ⟨138, false, (302491/500000)⟩⟩, ⟨.polynomial 36, [20, 62, 60], ⟨145, true, (335993/1000000)⟩⟩, ⟨.polynomial 37, [64, 36, 17], ⟨148, true, (13773/31250)⟩⟩, ⟨.polynomial 71, [62, 14, 59], ⟨156, true, (146503/500000)⟩⟩, ⟨.polynomial 72, [0, 43, 19], ⟨568, false, (10003/31250)⟩⟩, ⟨.polynomial 39, [60, 41], ⟨129, true, (6879/40000)⟩⟩]
def state14 : List Endpoint := [⟨129, true, (6879/40000)⟩, ⟨568, false, (10003/31250)⟩, ⟨156, true, (146503/500000)⟩, ⟨148, true, (13773/31250)⟩, ⟨145, true, (335993/1000000)⟩, ⟨138, false, (302491/500000)⟩, ⟨259, true, (58613/125000)⟩, ⟨257, true, (331733/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [10], ⟨13, true, (290023/1000000)⟩⟩, ⟨.polynomial 41, [5], ⟨134, false, (664007/1000000)⟩⟩, ⟨.polynomial 41, [36], ⟨145, false, (13497/25000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [46, 61, 81, 21, 85, 25], ⟨479, true, (147011/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [52, 6, 39, 77, 57, 53, 83], ⟨69, false, (265119/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [53, 7, 40, 78, 53], ⟨126, false, (441353/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,9, false⟩, [54, 8, 41, 79, 53, 6], ⟨269, false, (75463/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [55, 9, 42, 80, 84, 79, 41], ⟨346, true, (73531/500000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (73531/500000)⟩, ⟨269, false, (75463/200000)⟩, ⟨126, false, (441353/1000000)⟩, ⟨69, false, (265119/500000)⟩, ⟨479, true, (147011/1000000)⟩, ⟨145, false, (13497/25000)⟩, ⟨134, false, (664007/1000000)⟩, ⟨13, true, (290023/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [56, 10, 43, 81, 39, 78], ⟨356, true, (26221/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,8, true⟩, [57, 11, 44, 82, 28, 73], ⟨568, true, (39501/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,9, false⟩, [58, 12, 45, 83, 16, 73], ⟨569, true, (88257/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,8, true⟩, [59, 13, 46, 84, 34, 56], ⟨168, false, (363577/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [60, 77, 39, 19, 87, 16], ⟨457, true, (38961/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 1,8, true⟩, [61, 78, 40, 20, 36, 58], ⟨178, false, (377259/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [53, 80, 28, 6, 13, 25, 42], ⟨16, true, (4679/25000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [53, 32, 29, 6, 86, 84, 48], ⟨468, true, (146493/1000000)⟩⟩]
def state16 : List Endpoint := [⟨468, true, (146493/1000000)⟩, ⟨16, true, (4679/25000)⟩, ⟨178, false, (377259/1000000)⟩, ⟨457, true, (38961/250000)⟩, ⟨168, false, (363577/1000000)⟩, ⟨569, true, (88257/500000)⟩, ⟨568, true, (39501/250000)⟩, ⟨356, true, (26221/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [13, 81, 83, 3, 27, 26], ⟨17, true, (1377/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,5, true⟩, [14, 82, 84, 4, 92, 65], ⟨257, false, (25497/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [15, 83, 85, 5, 26, 92], ⟨127, true, (204429/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 84, 86, 6, 63, 17], ⟨347, false, (97591/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [17, 85, 87, 7, 92, 66], ⟨357, false, (545863/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [18, 86, 88, 8, 55, 91], ⟨137, true, (198809/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [19, 87, 89, 9, 91, 67], ⟨578, false, (52489/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [20, 88, 90, 10, 26, 87], ⟨178, true, (19547/100000)⟩⟩]
def state17 : List Endpoint := [⟨178, true, (19547/100000)⟩, ⟨578, false, (52489/100000)⟩, ⟨137, true, (198809/1000000)⟩, ⟨357, false, (545863/1000000)⟩, ⟨347, false, (97591/200000)⟩, ⟨127, true, (204429/1000000)⟩, ⟨257, false, (25497/50000)⟩, ⟨17, true, (1377/12500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [69, 45, 14, 26, 55, 56, 100], ⟨236, true, (113273/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,5, true⟩, [70, 46, 15, 27, 71, 55], ⟨356, false, (18529/62500)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,1, true⟩, [3, 85, 16, 43, 100, 7, 49], ⟨126, true, (293607/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [4, 86, 17, 44, 97, 5, 51], ⟨136, true, (48113/200000)⟩⟩, ⟨.polynomial 43, [111, 13, 96], ⟨14, true, (9329/25000)⟩⟩, ⟨.polynomial 44, [109, 12, 94], ⟨15, true, (1851/6250)⟩⟩, ⟨.polynomial 73, [50, 3, 98], ⟨124, true, (517843/1000000)⟩⟩, ⟨.polynomial 45, [104, 44, 20], ⟨259, true, (470073/1000000)⟩⟩]
def state18 : List Endpoint := [⟨259, true, (470073/1000000)⟩, ⟨124, true, (517843/1000000)⟩, ⟨15, true, (1851/6250)⟩, ⟨14, true, (9329/25000)⟩, ⟨136, true, (48113/200000)⟩, ⟨126, true, (293607/1000000)⟩, ⟨356, false, (18529/62500)⟩, ⟨236, true, (113273/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨259, true, (470073/1000000)⟩, ⟨124, true, (517843/1000000)⟩, ⟨15, true, (1851/6250)⟩, ⟨14, true, (9329/25000)⟩, ⟨136, true, (48113/200000)⟩, ⟨126, true, (293607/1000000)⟩, ⟨356, false, (18529/62500)⟩, ⟨236, true, (113273/1000000)⟩, ⟨178, true, (19547/100000)⟩, ⟨357, false, (545863/1000000)⟩, ⟨347, false, (97591/200000)⟩, ⟨257, false, (25497/50000)⟩, ⟨468, true, (146493/1000000)⟩, ⟨178, false, (377259/1000000)⟩, ⟨457, true, (38961/250000)⟩, ⟨168, false, (363577/1000000)⟩, ⟨569, true, (88257/500000)⟩, ⟨568, true, (39501/250000)⟩, ⟨356, true, (26221/200000)⟩, ⟨346, true, (73531/500000)⟩, ⟨269, false, (75463/200000)⟩, ⟨126, false, (441353/1000000)⟩, ⟨69, false, (265119/500000)⟩, ⟨479, true, (147011/1000000)⟩, ⟨145, false, (13497/25000)⟩, ⟨134, false, (664007/1000000)⟩, ⟨13, true, (290023/1000000)⟩, ⟨568, false, (10003/31250)⟩, ⟨156, true, (146503/500000)⟩, ⟨138, false, (302491/500000)⟩, ⟨235, false, (347323/500000)⟩, ⟨369, true, (139879/1000000)⟩, ⟨367, true, (105281/1000000)⟩, ⟨567, true, (53503/500000)⟩, ⟨258, true, (225881/1000000)⟩, ⟨168, true, (212111/1000000)⟩, ⟨128, true, (216381/1000000)⟩, ⟨358, true, (11283/100000)⟩, ⟨235, true, (74963/500000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨59, false, (1270619997/1953125000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨12, false, (204727290521/500000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (2936701857/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 37, 41, 44, 46, 49, 51, 53, 55, 62, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [19, 4, 61], ⟨134, true, (480627/1000000)⟩⟩, ⟨.polynomial 74, [19, 33, 34], ⟨357, true, (10731/31250)⟩⟩, ⟨.polynomial 47, [20, 33, 18], ⟨359, true, (223749/500000)⟩⟩, ⟨.polynomial 48, [17, 63, 61], ⟨145, true, (85461/250000)⟩⟩, ⟨.polynomial 49, [65, 16, 39], ⟨148, true, (112901/250000)⟩⟩, ⟨.polynomial 50, [65, 28, 59], ⟨149, true, (333011/1000000)⟩⟩, ⟨.polynomial 51, [65, 18, 59], ⟨478, true, (332493/1000000)⟩⟩, ⟨.polynomial 75, [40, 24, 60], ⟨578, true, (35801/100000)⟩⟩]
def state19 : List Endpoint := [⟨578, true, (35801/100000)⟩, ⟨478, true, (332493/1000000)⟩, ⟨149, true, (333011/1000000)⟩, ⟨148, true, (112901/250000)⟩, ⟨145, true, (85461/250000)⟩, ⟨359, true, (223749/500000)⟩, ⟨357, true, (10731/31250)⟩, ⟨134, true, (480627/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 52, [16, 62, 58], ⟨189, true, (38147/100000)⟩⟩, ⟨.polynomial 76, [89, 72, 35, 47, 55], ⟨123, true, (124513/1000000)⟩⟩, ⟨.polynomial 6, [90, 47, 87, 79, 55], ⟨235, true, (7609/50000)⟩⟩, ⟨.polynomial 77, [1, 75, 80, 10, 40], ⟨234, true, (2907/31250)⟩⟩, ⟨.polynomial 8, [2, 49, 81, 75, 42], ⟨138, true, (113137/1000000)⟩⟩, ⟨.polynomial 54, [78, 0, 77, 76, 38], ⟨358, true, (29941/250000)⟩⟩, ⟨.polynomial 78, [2, 9, 15, 78, 39], ⟨248, true, (27159/200000)⟩⟩, ⟨.polynomial 9, [4, 43, 81, 78, 57], ⟨356, true, (131903/1000000)⟩⟩]
def state20 : List Endpoint := [⟨356, true, (131903/1000000)⟩, ⟨248, true, (27159/200000)⟩, ⟨358, true, (29941/250000)⟩, ⟨138, true, (113137/1000000)⟩, ⟨234, true, (2907/31250)⟩, ⟨235, true, (7609/50000)⟩, ⟨123, true, (124513/1000000)⟩, ⟨189, true, (38147/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 11, [58, 43, 82, 73, 44], ⟨258, false, (683577/1000000)⟩⟩, ⟨.polynomial 56, [20, 75, 19, 77, 41], ⟨17, true, (115297/1000000)⟩⟩, ⟨.polynomial 12, [19, 76, 85, 78, 42], ⟨127, true, (13047/62500)⟩⟩, ⟨.polynomial 59, [40, 25, 85, 23, 47], ⟨236, false, (370207/1000000)⟩⟩, ⟨.polynomial 79, [40, 35, 25, 71, 75], ⟨268, false, (393827/1000000)⟩⟩, ⟨.polynomial 60, [81, 13, 14, 79, 34], ⟨457, true, (170219/1000000)⟩⟩, ⟨.polynomial 61, [91, 79, 58, 8, 5], ⟨138, true, (16541/125000)⟩⟩, ⟨.polynomial 16, [90, 99, 80, 103, 57, 49, 69], ⟨128, true, (112149/500000)⟩⟩]
def state21 : List Endpoint := [⟨128, true, (112149/500000)⟩, ⟨138, true, (16541/125000)⟩, ⟨457, true, (170219/1000000)⟩, ⟨268, false, (393827/1000000)⟩, ⟨236, false, (370207/1000000)⟩, ⟨127, true, (13047/62500)⟩, ⟨17, true, (115297/1000000)⟩, ⟨258, false, (683577/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [19, 13, 1, 92, 88, 91, 49], ⟨258, true, (238157/1000000)⟩⟩, ⟨.polynomial 17, [86, 25, 80, 93, 19, 91, 67], ⟨469, true, (153651/1000000)⟩⟩, ⟨.polynomial 19, [77, 93, 17, 92, 81, 1, 67], ⟨168, true, (223877/1000000)⟩⟩, ⟨.polynomial 63, [92, 32, 23, 34, 26, 93, 67], ⟨246, true, (14097/100000)⟩⟩, ⟨.polynomial 80, [23, 35, 5, 0, 92, 33, 53], ⟨268, true, (73127/500000)⟩⟩, ⟨.polynomial 81, [25, 0, 24, 95, 91, 34, 68], ⟨246, true, (144569/1000000)⟩⟩, ⟨.polynomial 82, [19, 25, 16, 31, 99, 26, 55], ⟨258, true, (244779/1000000)⟩⟩, ⟨.polynomial 65, [15, 91, 63, 27, 29, 92, 56], ⟨567, true, (120769/1000000)⟩⟩]
def state22 : List Endpoint := [⟨567, true, (120769/1000000)⟩, ⟨258, true, (244779/1000000)⟩, ⟨246, true, (144569/1000000)⟩, ⟨268, true, (73127/500000)⟩, ⟨246, true, (14097/100000)⟩, ⟨168, true, (223877/1000000)⟩, ⟨469, true, (153651/1000000)⟩, ⟨258, true, (238157/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨567, true, (120769/1000000)⟩, ⟨258, true, (244779/1000000)⟩, ⟨246, true, (144569/1000000)⟩, ⟨168, true, (223877/1000000)⟩, ⟨469, true, (153651/1000000)⟩, ⟨128, true, (112149/500000)⟩, ⟨138, true, (16541/125000)⟩, ⟨457, true, (170219/1000000)⟩, ⟨268, false, (393827/1000000)⟩, ⟨236, false, (370207/1000000)⟩, ⟨127, true, (13047/62500)⟩, ⟨17, true, (115297/1000000)⟩, ⟨356, true, (131903/1000000)⟩, ⟨248, true, (27159/200000)⟩, ⟨358, true, (29941/250000)⟩, ⟨234, true, (2907/31250)⟩, ⟨235, true, (7609/50000)⟩, ⟨123, true, (124513/1000000)⟩, ⟨478, true, (332493/1000000)⟩, ⟨149, true, (333011/1000000)⟩, ⟨145, true, (85461/250000)⟩, ⟨359, true, (223749/500000)⟩, ⟨134, true, (480627/1000000)⟩, ⟨14, true, (9329/25000)⟩, ⟨136, true, (48113/200000)⟩, ⟨126, true, (293607/1000000)⟩, ⟨356, false, (18529/62500)⟩, ⟨357, false, (545863/1000000)⟩, ⟨347, false, (97591/200000)⟩, ⟨257, false, (25497/50000)⟩, ⟨468, true, (146493/1000000)⟩, ⟨346, true, (73531/500000)⟩, ⟨269, false, (75463/200000)⟩, ⟨126, false, (441353/1000000)⟩, ⟨69, false, (265119/500000)⟩, ⟨134, false, (664007/1000000)⟩, ⟨13, true, (290023/1000000)⟩, ⟨369, true, (139879/1000000)⟩, ⟨367, true, (105281/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨59, false, (1270619997/1953125000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨12, false, (204727290521/500000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (2936701857/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 25, 26, 28, 29, 31, 35, 36, 37, 38, 41, 42, 43, 44, 51, 52, 53, 54, 57, 58, 63, 64, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [12, 19, 37, 20, 21, 60, 35], ⟨569, true, (5021/25000)⟩⟩, ⟨.polynomial 83, [77, 56, 24, 39, 37, 59, 36], ⟨67, true, (6979/50000)⟩⟩, ⟨.polynomial 22, [68, 54, 7, 2, 3, 57, 41], ⟨267, true, (2166/15625)⟩⟩, ⟨.polynomial 23, [65, 55, 9, 3, 17, 58, 42], ⟨367, true, (4443/40000)⟩⟩, ⟨.polynomial 24, [70, 54, 9, 3, 5, 58, 43], ⟨269, true, (5389/25000)⟩⟩, ⟨.polynomial 25, [67, 55, 11, 4, 19, 59, 44], ⟨369, true, (15091/100000)⟩⟩, ⟨.polynomial 67, [77, 17, 63], ⟨15, true, (301297/1000000)⟩⟩, ⟨.polynomial 68, [16, 72, 33], ⟨235, false, (573671/1000000)⟩⟩]
def state23 : List Endpoint := [⟨235, false, (573671/1000000)⟩, ⟨15, true, (301297/1000000)⟩, ⟨369, true, (15091/100000)⟩, ⟨269, true, (5389/25000)⟩, ⟨367, true, (4443/40000)⟩, ⟨267, true, (2166/15625)⟩, ⟨67, true, (6979/50000)⟩, ⟨569, true, (5021/25000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [10, 33, 68], ⟨124, true, (66397/125000)⟩⟩, ⟨.polynomial 33, [74, 6, 9], ⟨257, true, (352393/1000000)⟩⟩, ⟨.polynomial 34, [75, 5, 9], ⟨259, true, (2547/5000)⟩⟩, ⟨.polynomial 84, [44, 19, 14], ⟨128, false, (611303/1000000)⟩⟩, ⟨.polynomial 85, [37, 44, 66], ⟨129, true, (48823/250000)⟩⟩, ⟨.polynomial 86, [44, 9, 71], ⟨347, true, (351137/1000000)⟩⟩, ⟨.polynomial 36, [21, 73, 71], ⟨145, true, (356219/1000000)⟩⟩, ⟨.polynomial 37, [75, 45, 18], ⟨148, true, (46337/100000)⟩⟩]
def state24 : List Endpoint := [⟨148, true, (46337/100000)⟩, ⟨145, true, (356219/1000000)⟩, ⟨347, true, (351137/1000000)⟩, ⟨129, true, (48823/250000)⟩, ⟨128, false, (611303/1000000)⟩, ⟨259, true, (2547/5000)⟩, ⟨257, true, (352393/1000000)⟩, ⟨124, true, (66397/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 71, [73, 16, 71], ⟨156, true, (306769/1000000)⟩⟩, ⟨.polynomial 72, [0, 56, 20], ⟨568, false, (294567/1000000)⟩⟩, ⟨.polynomial 40, [11], ⟨13, true, (301297/1000000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (643781/1000000)⟩⟩, ⟨.polynomial 41, [42], ⟨145, false, (519373/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [55, 72, 90, 19, 94, 25], ⟨479, true, (148671/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,1, false⟩, [64, 5, 47, 87, 69, 66], ⟨16, false, (488037/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [65, 6, 48, 88, 69, 66, 93], ⟨69, false, (8258/15625)⟩⟩]
def state25 : List Endpoint := [⟨69, false, (8258/15625)⟩, ⟨16, false, (488037/1000000)⟩, ⟨479, true, (148671/1000000)⟩, ⟨145, false, (519373/1000000)⟩, ⟨134, false, (643781/1000000)⟩, ⟨13, true, (301297/1000000)⟩, ⟨568, false, (294567/1000000)⟩, ⟨156, true, (306769/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [66, 7, 49, 89, 66], ⟨126, false, (42759/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,9, false⟩, [67, 8, 50, 90, 66, 12], ⟨269, false, (181163/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [68, 9, 51, 91, 42, 88], ⟨356, true, (26887/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [69, 10, 52, 92, 95, 41, 33], ⟨368, true, (53459/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,8, true⟩, [70, 11, 53, 93, 29, 84], ⟨568, true, (168769/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,8, true⟩, [71, 12, 54, 94, 34, 68], ⟨168, false, (68663/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [72, 87, 40, 20, 97, 15], ⟨457, true, (172849/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 1,8, true⟩, [73, 88, 41, 21, 36, 70], ⟨178, false, (355763/1000000)⟩⟩]
def state26 : List Endpoint := [⟨178, false, (355763/1000000)⟩, ⟨457, true, (172849/1000000)⟩, ⟨168, false, (68663/200000)⟩, ⟨568, true, (168769/1000000)⟩, ⟨368, true, (53459/500000)⟩, ⟨356, true, (26887/200000)⟩, ⟨269, false, (181163/500000)⟩, ⟨126, false, (42759/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 3,4, false⟩, [61, 32, 29, 97, 47, 96, 18], ⟨346, true, (150809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [13, 93, 57, 0, 13], ⟨136, false, (99993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [62, 92, 30, 1, 15, 57, 45], ⟨16, true, (41889/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [62, 35, 31, 8, 98, 96, 53], ⟨468, true, (75991/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [15, 93, 95, 5, 59, 29], ⟨17, true, (120769/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,5, true⟩, [16, 94, 96, 6, 104, 79], ⟨257, false, (497407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [17, 95, 97, 7, 29, 104], ⟨127, true, (109691/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [18, 96, 98, 8, 61, 101], ⟨137, true, (210331/1000000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (210331/1000000)⟩, ⟨127, true, (109691/500000)⟩, ⟨257, false, (497407/1000000)⟩, ⟨17, true, (120769/1000000)⟩, ⟨468, true, (75991/500000)⟩, ⟨16, true, (41889/200000)⟩, ⟨136, false, (99993/250000)⟩, ⟨346, true, (150809/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨137, true, (210331/1000000)⟩, ⟨127, true, (109691/500000)⟩, ⟨257, false, (497407/1000000)⟩, ⟨17, true, (120769/1000000)⟩, ⟨468, true, (75991/500000)⟩, ⟨16, true, (41889/200000)⟩, ⟨136, false, (99993/250000)⟩, ⟨346, true, (150809/1000000)⟩, ⟨178, false, (355763/1000000)⟩, ⟨457, true, (172849/1000000)⟩, ⟨168, false, (68663/200000)⟩, ⟨568, true, (168769/1000000)⟩, ⟨368, true, (53459/500000)⟩, ⟨356, true, (26887/200000)⟩, ⟨269, false, (181163/500000)⟩, ⟨126, false, (42759/100000)⟩, ⟨69, false, (8258/15625)⟩, ⟨16, false, (488037/1000000)⟩, ⟨479, true, (148671/1000000)⟩, ⟨145, false, (519373/1000000)⟩, ⟨134, false, (643781/1000000)⟩, ⟨13, true, (301297/1000000)⟩, ⟨568, false, (294567/1000000)⟩, ⟨156, true, (306769/1000000)⟩, ⟨148, true, (46337/100000)⟩, ⟨128, false, (611303/1000000)⟩, ⟨259, true, (2547/5000)⟩, ⟨235, false, (573671/1000000)⟩, ⟨369, true, (15091/100000)⟩, ⟨367, true, (4443/40000)⟩, ⟨569, true, (5021/25000)⟩, ⟨567, true, (120769/1000000)⟩, ⟨258, true, (244779/1000000)⟩, ⟨246, true, (144569/1000000)⟩, ⟨168, true, (223877/1000000)⟩, ⟨469, true, (153651/1000000)⟩, ⟨128, true, (112149/500000)⟩, ⟨138, true, (16541/125000)⟩, ⟨248, true, (27159/200000)⟩, ⟨358, true, (29941/250000)⟩, ⟨235, true, (7609/50000)⟩, ⟨123, true, (124513/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (2936701857/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 32, 34, 36, 39, 40, 41, 42, 43, 44, 45, 46, 53, 54, 56, 57, 79, 80, 81, 82, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [19, 56, 58, 9, 60, 42], ⟨578, false, (64129/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [20, 57, 59, 10, 25, 56], ⟨178, true, (207241/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [44, 36, 13, 25, 42, 43, 69], ⟨236, true, (231/2000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,5, true⟩, [45, 37, 14, 26, 46, 42], ⟨356, false, (53033/200000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,1, true⟩, [3, 55, 15, 35, 69, 5, 40], ⟨126, true, (12263/40000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [4, 56, 16, 36, 66, 5, 42], ⟨136, true, (51961/200000)⟩⟩, ⟨.polynomial 43, [79, 11, 65], ⟨14, true, (79089/200000)⟩⟩, ⟨.polynomial 44, [77, 10, 63], ⟨15, true, (306769/1000000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (306769/1000000)⟩, ⟨14, true, (79089/200000)⟩, ⟨136, true, (51961/200000)⟩, ⟨126, true, (12263/40000)⟩, ⟨356, false, (53033/200000)⟩, ⟨236, true, (231/2000)⟩, ⟨178, true, (207241/1000000)⟩, ⟨578, false, (64129/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 73, [41, 3, 67], ⟨124, true, (34009/62500)⟩⟩, ⟨.polynomial 0, [73, 4, 32], ⟨125, true, (88293/125000)⟩⟩, ⟨.polynomial 46, [17, 4, 69], ⟨134, true, (251807/500000)⟩⟩, ⟨.polynomial 87, [24, 5, 34], ⟨135, true, (701009/1000000)⟩⟩, ⟨.polynomial 74, [25, 41, 43], ⟨357, true, (366279/1000000)⟩⟩, ⟨.polynomial 47, [26, 41, 43], ⟨359, true, (97237/200000)⟩⟩, ⟨.polynomial 48, [23, 72, 70], ⟨145, true, (358849/1000000)⟩⟩, ⟨.polynomial 49, [74, 19, 49], ⟨148, true, (468859/1000000)⟩⟩]
def state29 : List Endpoint := [⟨148, true, (468859/1000000)⟩, ⟨145, true, (358849/1000000)⟩, ⟨359, true, (97237/200000)⟩, ⟨357, true, (366279/1000000)⟩, ⟨135, true, (701009/1000000)⟩, ⟨134, true, (251807/500000)⟩, ⟨125, true, (88293/125000)⟩, ⟨124, true, (34009/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [74, 34, 68], ⟨149, true, (334671/1000000)⟩⟩, ⟨.polynomial 51, [74, 21, 68], ⟨478, true, (168991/500000)⟩⟩, ⟨.polynomial 2, [41, 29, 52], ⟨158, true, (139883/200000)⟩⟩, ⟨.polynomial 75, [50, 30, 70], ⟨578, true, (191269/500000)⟩⟩, ⟨.polynomial 52, [18, 72, 68], ⟨189, true, (393241/1000000)⟩⟩, ⟨.polynomial 4, [97, 11, 96, 61, 68], ⟨123, true, (7809/62500)⟩⟩, ⟨.polynomial 88, [0, 60, 89, 13, 47], ⟨234, true, (110537/1000000)⟩⟩, ⟨.polynomial 89, [1, 55, 90, 13, 48], ⟨235, true, (157489/1000000)⟩⟩]
def state30 : List Endpoint := [⟨235, true, (157489/1000000)⟩, ⟨234, true, (110537/1000000)⟩, ⟨123, true, (7809/62500)⟩, ⟨189, true, (393241/1000000)⟩, ⟨578, true, (191269/500000)⟩, ⟨158, true, (139883/200000)⟩, ⟨478, true, (168991/500000)⟩, ⟨149, true, (334671/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 76, [100, 12, 45, 0, 70], ⟨123, true, (129839/1000000)⟩⟩, ⟨.polynomial 6, [101, 64, 99, 92, 52], ⟨38, true, (105483/1000000)⟩⟩, ⟨.polynomial 8, [1, 65, 93, 14, 53], ⟨138, true, (140749/1000000)⟩⟩, ⟨.polynomial 54, [90, 0, 89, 15, 47], ⟨358, true, (130219/1000000)⟩⟩, ⟨.polynomial 78, [5, 12, 19, 90, 48], ⟨248, true, (159109/1000000)⟩⟩, ⟨.polynomial 11, [74, 51, 93, 10, 52], ⟨258, false, (116483/200000)⟩⟩, ⟨.polynomial 90, [18, 90, 2, 15, 72], ⟨345, true, (135629/1000000)⟩⟩, ⟨.polynomial 91, [52, 84, 100, 25, 48], ⟨139, true, (221753/1000000)⟩⟩]
def state31 : List Endpoint := [⟨139, true, (221753/1000000)⟩, ⟨345, true, (135629/1000000)⟩, ⟨258, false, (116483/200000)⟩, ⟨248, true, (159109/1000000)⟩, ⟨358, true, (130219/1000000)⟩, ⟨138, true, (140749/1000000)⟩, ⟨38, true, (105483/1000000)⟩, ⟨123, true, (129839/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨139, true, (221753/1000000)⟩, ⟨345, true, (135629/1000000)⟩, ⟨258, false, (116483/200000)⟩, ⟨248, true, (159109/1000000)⟩, ⟨358, true, (130219/1000000)⟩, ⟨38, true, (105483/1000000)⟩, ⟨123, true, (129839/1000000)⟩, ⟨235, true, (157489/1000000)⟩, ⟨234, true, (110537/1000000)⟩, ⟨189, true, (393241/1000000)⟩, ⟨578, true, (191269/500000)⟩, ⟨158, true, (139883/200000)⟩, ⟨478, true, (168991/500000)⟩, ⟨149, true, (334671/1000000)⟩, ⟨148, true, (468859/1000000)⟩, ⟨145, true, (358849/1000000)⟩, ⟨359, true, (97237/200000)⟩, ⟨357, true, (366279/1000000)⟩, ⟨135, true, (701009/1000000)⟩, ⟨134, true, (251807/500000)⟩, ⟨125, true, (88293/125000)⟩, ⟨124, true, (34009/62500)⟩, ⟨15, true, (306769/1000000)⟩, ⟨14, true, (79089/200000)⟩, ⟨136, true, (51961/200000)⟩, ⟨126, true, (12263/40000)⟩, ⟨356, false, (53033/200000)⟩, ⟨236, true, (231/2000)⟩, ⟨257, false, (497407/1000000)⟩, ⟨468, true, (75991/500000)⟩, ⟨136, false, (99993/250000)⟩, ⟨178, false, (355763/1000000)⟩, ⟨168, false, (68663/200000)⟩, ⟨368, true, (53459/500000)⟩, ⟨269, false, (181163/500000)⟩, ⟨126, false, (42759/100000)⟩, ⟨69, false, (8258/15625)⟩, ⟨145, false, (519373/1000000)⟩, ⟨134, false, (643781/1000000)⟩, ⟨13, true, (301297/1000000)⟩, ⟨568, false, (294567/1000000)⟩, ⟨156, true, (306769/1000000)⟩, ⟨259, true, (2547/5000)⟩, ⟨367, true, (4443/40000)⟩, ⟨258, true, (244779/1000000)⟩, ⟨168, true, (223877/1000000)⟩, ⟨469, true, (153651/1000000)⟩, ⟨128, true, (112149/500000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (2936701857/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨35, true, (53091/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 36, 38, 40, 42, 44, 46, 47, 48, 51, 52, 53, 54, 55, 58, 61, 64, 66, 67, 68, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 96, 98, 99, 100, 102, 103, 104, 106, 107, 108] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 56, [23, 61, 22, 63, 37], ⟨17, true, (125739/1000000)⟩⟩, ⟨.polynomial 12, [22, 62, 21, 64, 38], ⟨127, true, (111957/500000)⟩⟩, ⟨.polynomial 59, [29, 43, 69, 26, 37], ⟨356, true, (139371/1000000)⟩⟩, ⟨.polynomial 59, [38, 29, 70, 27, 44], ⟨236, false, (145419/500000)⟩⟩, ⟨.polynomial 92, [39, 44, 71, 49, 45], ⟨268, false, (42839/125000)⟩⟩, ⟨.polynomial 93, [35, 45, 2, 50, 46], ⟨368, false, (17647/62500)⟩⟩, ⟨.polynomial 94, [30, 61, 39, 65, 38], ⟨369, true, (78633/500000)⟩⟩, ⟨.polynomial 60, [70, 17, 19, 68, 38], ⟨457, true, (188351/1000000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (188351/1000000)⟩, ⟨369, true, (78633/500000)⟩, ⟨368, false, (17647/62500)⟩, ⟨268, false, (42839/125000)⟩, ⟨236, false, (145419/500000)⟩, ⟨356, true, (139371/1000000)⟩, ⟨127, true, (111957/500000)⟩, ⟨17, true, (125739/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 61, [77, 19, 55, 12, 10], ⟨138, true, (20229/125000)⟩⟩, ⟨.polynomial 95, [82, 65, 79, 55, 45], ⟨479, true, (149157/1000000)⟩⟩, ⟨.polynomial 16, [30, 15, 21, 86, 54, 49, 62], ⟨128, true, (245863/1000000)⟩⟩, ⟨.polynomial 62, [25, 18, 2, 79, 77, 31, 49], ⟨258, true, (263981/1000000)⟩⟩, ⟨.polynomial 96, [74, 54, 68, 80, 2, 79, 40], ⟨469, true, (15827/100000)⟩⟩, ⟨.polynomial 19, [68, 33, 22, 80, 72, 1, 63], ⟨168, true, (236583/1000000)⟩⟩, ⟨.polynomial 63, [15, 39, 29, 41, 33, 81, 63], ⟨246, true, (74843/500000)⟩⟩, ⟨.polynomial 80, [29, 42, 6, 0, 81, 40, 53], ⟨268, true, (10377/62500)⟩⟩]
def state33 : List Endpoint := [⟨268, true, (10377/62500)⟩, ⟨246, true, (74843/500000)⟩, ⟨168, true, (236583/1000000)⟩, ⟨469, true, (15827/100000)⟩, ⟨258, true, (263981/1000000)⟩, ⟨128, true, (245863/1000000)⟩, ⟨479, true, (149157/1000000)⟩, ⟨138, true, (20229/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 81, [31, 0, 30, 83, 81, 41, 64], ⟨246, true, (15959/100000)⟩⟩, ⟨.polynomial 97, [18, 6, 32, 86, 35, 20, 55], ⟨258, true, (276889/1000000)⟩⟩, ⟨.polynomial 98, [33, 51, 32, 15, 83, 42, 66], ⟨346, true, (154959/1000000)⟩⟩, ⟨.polynomial 65, [16, 82, 62, 34, 36, 83, 57], ⟨567, true, (134959/1000000)⟩⟩, ⟨.polynomial 99, [17, 34, 53, 35, 24, 84, 58], ⟨568, true, (17991/100000)⟩⟩, ⟨.polynomial 66, [18, 34, 14, 36, 37, 85, 59], ⟨569, true, (230347/1000000)⟩⟩, ⟨.polynomial 100, [98, 1, 91, 94, 27, 89, 48], ⟨28, true, (132711/1000000)⟩⟩, ⟨.polynomial 101, [29, 2, 14, 90, 92, 64, 49], ⟨128, true, (252443/1000000)⟩⟩]
def state34 : List Endpoint := [⟨128, true, (252443/1000000)⟩, ⟨28, true, (132711/1000000)⟩, ⟨569, true, (230347/1000000)⟩, ⟨568, true, (17991/100000)⟩, ⟨567, true, (134959/1000000)⟩, ⟨346, true, (154959/1000000)⟩, ⟨258, true, (276889/1000000)⟩, ⟨246, true, (15959/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨128, true, (252443/1000000)⟩, ⟨28, true, (132711/1000000)⟩, ⟨569, true, (230347/1000000)⟩, ⟨568, true, (17991/100000)⟩, ⟨567, true, (134959/1000000)⟩, ⟨346, true, (154959/1000000)⟩, ⟨258, true, (276889/1000000)⟩, ⟨246, true, (15959/100000)⟩, ⟨168, true, (236583/1000000)⟩, ⟨469, true, (15827/100000)⟩, ⟨479, true, (149157/1000000)⟩, ⟨138, true, (20229/125000)⟩, ⟨457, true, (188351/1000000)⟩, ⟨368, false, (17647/62500)⟩, ⟨268, false, (42839/125000)⟩, ⟨236, false, (145419/500000)⟩, ⟨356, true, (139371/1000000)⟩, ⟨127, true, (111957/500000)⟩, ⟨17, true, (125739/1000000)⟩, ⟨139, true, (221753/1000000)⟩, ⟨345, true, (135629/1000000)⟩, ⟨248, true, (159109/1000000)⟩, ⟨358, true, (130219/1000000)⟩, ⟨235, true, (157489/1000000)⟩, ⟨234, true, (110537/1000000)⟩, ⟨135, true, (701009/1000000)⟩, ⟨125, true, (88293/125000)⟩, ⟨15, true, (306769/1000000)⟩, ⟨136, true, (51961/200000)⟩, ⟨126, true, (12263/40000)⟩, ⟨356, false, (53033/200000)⟩, ⟨257, false, (497407/1000000)⟩, ⟨468, true, (75991/500000)⟩, ⟨368, true, (53459/500000)⟩, ⟨269, false, (181163/500000)⟩, ⟨126, false, (42759/100000)⟩, ⟨134, false, (643781/1000000)⟩, ⟨13, true, (301297/1000000)⟩, ⟨156, true, (306769/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (2936701857/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 32, 42, 44, 46, 48, 49, 50, 52, 53, 57, 58, 59, 62, 63, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 22, [26, 48, 0, 4, 6, 51, 39], ⟨267, true, (76047/500000)⟩⟩, ⟨.polynomial 23, [26, 49, 12, 5, 23, 52, 40], ⟨367, true, (7509/62500)⟩⟩, ⟨.polynomial 102, [65, 10, 29, 35, 39, 5, 42], ⟨68, true, (245063/1000000)⟩⟩, ⟨.polynomial 25, [28, 49, 14, 5, 25, 53, 42], ⟨369, true, (84101/500000)⟩⟩, ⟨.polynomial 67, [65, 22, 56], ⟨15, true, (311739/1000000)⟩⟩, ⟨.polynomial 68, [20, 63, 35], ⟨235, false, (463003/1000000)⟩⟩, ⟨.polynomial 69, [13, 35, 61], ⟨124, true, (111833/200000)⟩⟩, ⟨.polynomial 103, [14, 6, 60], ⟨247, true, (101171/250000)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (101171/250000)⟩, ⟨124, true, (111833/200000)⟩, ⟨235, false, (463003/1000000)⟩, ⟨15, true, (311739/1000000)⟩, ⟨369, true, (84101/500000)⟩, ⟨68, true, (245063/1000000)⟩, ⟨367, true, (7509/62500)⟩, ⟨267, true, (76047/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 33, [66, 7, 12], ⟨257, true, (380053/1000000)⟩⟩, ⟨.polynomial 84, [44, 23, 17], ⟨128, false, (533719/1000000)⟩⟩, ⟨.polynomial 85, [39, 44, 60], ⟨129, true, (223249/1000000)⟩⟩, ⟨.polynomial 104, [16, 39, 66], ⟨134, true, (126941/250000)⟩⟩, ⟨.polynomial 104, [48, 17, 67], ⟨136, false, (197911/500000)⟩⟩, ⟨.polynomial 86, [18, 11, 66], ⟨347, true, (368103/1000000)⟩⟩, ⟨.polynomial 105, [19, 10, 23], ⟨349, true, (481431/1000000)⟩⟩, ⟨.polynomial 106, [31, 43, 53], ⟨135, true, (141189/200000)⟩⟩]
def state36 : List Endpoint := [⟨135, true, (141189/200000)⟩, ⟨349, true, (481431/1000000)⟩, ⟨347, true, (368103/1000000)⟩, ⟨136, false, (197911/500000)⟩, ⟨134, true, (126941/250000)⟩, ⟨129, true, (223249/1000000)⟩, ⟨128, false, (533719/1000000)⟩, ⟨257, true, (380053/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 70, [3, 29, 24], ⟨138, false, (441591/1000000)⟩⟩, ⟨.polynomial 36, [29, 71, 69], ⟨145, true, (374351/1000000)⟩⟩, ⟨.polynomial 37, [73, 50, 26], ⟨148, true, (96313/200000)⟩⟩, ⟨.polynomial 107, [73, 29, 68], ⟨149, true, (335157/1000000)⟩⟩, ⟨.polynomial 71, [72, 24, 71], ⟨156, true, (320959/1000000)⟩⟩, ⟨.polynomial 72, [60, 24, 29], ⟨156, false, (5109/12500)⟩⟩, ⟨.polynomial 72, [1, 61, 30], ⟨568, false, (267671/1000000)⟩⟩, ⟨.polynomial 72, [2, 26, 31], ⟨158, true, (184363/250000)⟩⟩]
def state37 : List Endpoint := [⟨158, true, (184363/250000)⟩, ⟨568, false, (267671/1000000)⟩, ⟨156, false, (5109/12500)⟩, ⟨156, true, (320959/1000000)⟩, ⟨149, true, (335157/1000000)⟩, ⟨148, true, (96313/200000)⟩, ⟨145, true, (374351/1000000)⟩, ⟨138, false, (441591/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 38, [28, 27, 72], ⟨578, true, (407869/1000000)⟩⟩, ⟨.polynomial 40, [20], ⟨13, true, (311739/1000000)⟩⟩, ⟨.polynomial 41, [8], ⟨134, false, (625649/1000000)⟩⟩, ⟨.polynomial 41, [15], ⟨145, false, (123059/250000)⟩⟩, ⟨.polynomial 42, [48], ⟨135, false, (864371/1000000)⟩⟩, ⟨.polynomial 42, [13], ⟨345, false, (58811/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [72, 9, 59, 88, 72], ⟨126, false, (2067/5000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,9, false⟩, [73, 10, 60, 89, 72, 20], ⟨269, false, (34643/100000)⟩⟩]
def state38 : List Endpoint := [⟨269, false, (34643/100000)⟩, ⟨126, false, (2067/5000)⟩, ⟨345, false, (58811/200000)⟩, ⟨135, false, (864371/1000000)⟩, ⟨145, false, (123059/250000)⟩, ⟨134, false, (625649/1000000)⟩, ⟨13, true, (311739/1000000)⟩, ⟨578, true, (407869/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [74, 11, 61, 90, 55, 16], ⟨356, true, (140447/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [75, 12, 62, 91, 93, 55, 44], ⟨368, true, (3579/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [76, 13, 63, 92, 55, 90, 15], ⟨468, true, (81161/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,8, true⟩, [77, 14, 64, 93, 41, 11], ⟨568, true, (47577/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [78, 88, 53, 27, 95, 18], ⟨457, true, (193087/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,4, false⟩, [68, 41, 36, 95, 61, 57, 23], ⟨346, true, (83183/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [11, 93, 66, 0, 11], ⟨136, false, (366283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [12, 94, 67, 1, 24, 19], ⟨469, true, (40171/250000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (40171/250000)⟩, ⟨136, false, (366283/1000000)⟩, ⟨346, true, (83183/500000)⟩, ⟨457, true, (193087/1000000)⟩, ⟨568, true, (47577/250000)⟩, ⟨468, true, (81161/500000)⟩, ⟨368, true, (3579/31250)⟩, ⟨356, true, (140447/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨469, true, (40171/250000)⟩, ⟨136, false, (366283/1000000)⟩, ⟨346, true, (83183/500000)⟩, ⟨457, true, (193087/1000000)⟩, ⟨568, true, (47577/250000)⟩, ⟨468, true, (81161/500000)⟩, ⟨368, true, (3579/31250)⟩, ⟨356, true, (140447/1000000)⟩, ⟨269, false, (34643/100000)⟩, ⟨126, false, (2067/5000)⟩, ⟨345, false, (58811/200000)⟩, ⟨135, false, (864371/1000000)⟩, ⟨145, false, (123059/250000)⟩, ⟨134, false, (625649/1000000)⟩, ⟨13, true, (311739/1000000)⟩, ⟨578, true, (407869/1000000)⟩, ⟨158, true, (184363/250000)⟩, ⟨568, false, (267671/1000000)⟩, ⟨156, false, (5109/12500)⟩, ⟨156, true, (320959/1000000)⟩, ⟨148, true, (96313/200000)⟩, ⟨145, true, (374351/1000000)⟩, ⟨138, false, (441591/1000000)⟩, ⟨135, true, (141189/200000)⟩, ⟨134, true, (126941/250000)⟩, ⟨129, true, (223249/1000000)⟩, ⟨128, false, (533719/1000000)⟩, ⟨247, true, (101171/250000)⟩, ⟨124, true, (111833/200000)⟩, ⟨235, false, (463003/1000000)⟩, ⟨369, true, (84101/500000)⟩, ⟨68, true, (245063/1000000)⟩, ⟨367, true, (7509/62500)⟩, ⟨128, true, (252443/1000000)⟩, ⟨28, true, (132711/1000000)⟩, ⟨567, true, (134959/1000000)⟩, ⟨258, true, (276889/1000000)⟩, ⟨246, true, (15959/100000)⟩, ⟨168, true, (236583/1000000)⟩, ⟨138, true, (20229/125000)⟩, ⟨139, true, (221753/1000000)⟩, ⟨345, true, (135629/1000000)⟩, ⟨358, true, (130219/1000000)⟩, ⟨235, true, (157489/1000000)⟩, ⟨125, true, (88293/125000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 44, 46, 47, 48, 51, 59, 60, 62, 63, 66, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 104, 105] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [12, 57, 59, 3, 28, 44], ⟨127, true, (239097/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [13, 58, 60, 4, 11, 14], ⟨347, false, (222397/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [14, 59, 61, 5, 26, 25], ⟨137, true, (22931/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [15, 60, 62, 6, 64, 48], ⟨578, false, (495821/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [16, 61, 63, 7, 24, 20], ⟨178, true, (230313/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,6, true⟩, [23, 61, 40, 62, 68, 14], ⟨267, false, (20411/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [51, 44, 10, 25, 51], ⟨156, false, (199161/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 1,8, true⟩, [52, 45, 11, 26, 52], ⟨168, false, (156973/500000)⟩⟩]
def state40 : List Endpoint := [⟨168, false, (156973/500000)⟩, ⟨156, false, (199161/500000)⟩, ⟨267, false, (20411/100000)⟩, ⟨178, true, (230313/1000000)⟩, ⟨578, false, (495821/1000000)⟩, ⟨137, true, (22931/100000)⟩, ⟨347, false, (222397/500000)⟩, ⟨127, true, (239097/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,5, true⟩, [53, 3, 23, 65, 55, 44], ⟨257, false, (59/125)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 4,5, false⟩, [54, 4, 24, 66, 30, 70], ⟨457, true, (195507/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [55, 5, 25, 67, 55], ⟨178, false, (40543/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,1, true⟩, [7, 64, 15, 46, 55, 10, 44], ⟨126, true, (33037/100000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [8, 65, 16, 47, 35, 9, 51], ⟨136, true, (289789/1000000)⟩⟩, ⟨.polynomial 108, [78, 44, 17], ⟨58, true, (528371/1000000)⟩⟩, ⟨.polynomial 73, [51, 2, 74], ⟨124, true, (7287/12500)⟩⟩, ⟨.polynomial 0, [78, 3, 34], ⟨125, true, (744329/1000000)⟩⟩]
def state41 : List Endpoint := [⟨125, true, (744329/1000000)⟩, ⟨124, true, (7287/12500)⟩, ⟨58, true, (528371/1000000)⟩, ⟨136, true, (289789/1000000)⟩, ⟨126, true, (33037/100000)⟩, ⟨178, false, (40543/125000)⟩, ⟨457, true, (195507/1000000)⟩, ⟨257, false, (59/125)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 46, [18, 3, 76], ⟨134, true, (109831/200000)⟩⟩, ⟨.polynomial 109, [19, 49, 75], ⟨347, true, (37951/100000)⟩⟩, ⟨.polynomial 109, [16, 50, 76], ⟨346, false, (4633/20000)⟩⟩, ⟨.polynomial 110, [21, 49, 19], ⟨349, true, (123813/250000)⟩⟩, ⟨.polynomial 87, [27, 7, 39], ⟨135, true, (150239/200000)⟩⟩, ⟨.polynomial 48, [11, 80, 78], ⟨145, true, (381507/1000000)⟩⟩, ⟨.polynomial 49, [82, 27, 60], ⟨148, true, (98381/200000)⟩⟩, ⟨.polynomial 51, [81, 28, 76], ⟨478, true, (174161/500000)⟩⟩]
def state42 : List Endpoint := [⟨478, true, (174161/500000)⟩, ⟨148, true, (98381/200000)⟩, ⟨145, true, (381507/1000000)⟩, ⟨135, true, (150239/200000)⟩, ⟨349, true, (123813/250000)⟩, ⟨346, false, (4633/20000)⟩, ⟨347, true, (37951/100000)⟩, ⟨134, true, (109831/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 2, [43, 28, 62], ⟨158, true, (14957/20000)⟩⟩, ⟨.polynomial 75, [60, 29, 78], ⟨578, true, (418267/1000000)⟩⟩, ⟨.polynomial 52, [21, 80, 76], ⟨189, true, (416313/1000000)⟩⟩, ⟨.polynomial 4, [94, 11, 93, 70, 76], ⟨123, true, (26249/200000)⟩⟩, ⟨.polynomial 89, [0, 64, 92, 12, 54], ⟨235, true, (197787/1000000)⟩⟩, ⟨.polynomial 76, [96, 8, 43, 0, 77], ⟨123, true, (75797/500000)⟩⟩, ⟨.polynomial 77, [0, 92, 94, 13, 52], ⟨234, true, (147579/1000000)⟩⟩, ⟨.polynomial 111, [0, 71, 1, 11, 44], ⟨239, true, (86153/500000)⟩⟩]
def state43 : List Endpoint := [⟨239, true, (86153/500000)⟩, ⟨234, true, (147579/1000000)⟩, ⟨123, true, (75797/500000)⟩, ⟨235, true, (197787/1000000)⟩, ⟨123, true, (26249/200000)⟩, ⟨189, true, (416313/1000000)⟩, ⟨578, true, (418267/1000000)⟩, ⟨158, true, (14957/20000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨239, true, (86153/500000)⟩, ⟨234, true, (147579/1000000)⟩, ⟨123, true, (75797/500000)⟩, ⟨189, true, (416313/1000000)⟩, ⟨578, true, (418267/1000000)⟩, ⟨158, true, (14957/20000)⟩, ⟨478, true, (174161/500000)⟩, ⟨148, true, (98381/200000)⟩, ⟨145, true, (381507/1000000)⟩, ⟨135, true, (150239/200000)⟩, ⟨346, false, (4633/20000)⟩, ⟨347, true, (37951/100000)⟩, ⟨134, true, (109831/200000)⟩, ⟨125, true, (744329/1000000)⟩, ⟨124, true, (7287/12500)⟩, ⟨58, true, (528371/1000000)⟩, ⟨126, true, (33037/100000)⟩, ⟨178, false, (40543/125000)⟩, ⟨257, false, (59/125)⟩, ⟨168, false, (156973/500000)⟩, ⟨156, false, (199161/500000)⟩, ⟨267, false, (20411/100000)⟩, ⟨578, false, (495821/1000000)⟩, ⟨136, false, (366283/1000000)⟩, ⟨368, true, (3579/31250)⟩, ⟨269, false, (34643/100000)⟩, ⟨126, false, (2067/5000)⟩, ⟨135, false, (864371/1000000)⟩, ⟨145, false, (123059/250000)⟩, ⟨134, false, (625649/1000000)⟩, ⟨13, true, (311739/1000000)⟩, ⟨568, false, (267671/1000000)⟩, ⟨156, true, (320959/1000000)⟩, ⟨138, false, (441591/1000000)⟩, ⟨129, true, (223249/1000000)⟩, ⟨247, true, (101171/250000)⟩, ⟨235, false, (463003/1000000)⟩, ⟨28, true, (132711/1000000)⟩, ⟨168, true, (236583/1000000)⟩, ⟨345, true, (135629/1000000)⟩, ⟨358, true, (130219/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 28, 33, 38, 40, 41, 43, 44, 45, 46, 49, 51, 54, 57, 59, 61, 66, 70, 73, 74, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 8, [2, 40, 59, 9, 33], ⟨235, true, (101453/500000)⟩⟩, ⟨.polynomial 8, [3, 41, 60, 10, 37], ⟨138, true, (96761/500000)⟩⟩, ⟨.polynomial 54, [41, 0, 59, 11, 31], ⟨358, true, (153613/1000000)⟩⟩, ⟨.polynomial 78, [4, 10, 17, 60, 32], ⟨248, true, (40537/200000)⟩⟩, ⟨.polynomial 9, [3, 36, 62, 13, 47], ⟨356, true, (10197/62500)⟩⟩, ⟨.polynomial 10, [4, 10, 18, 2, 32], ⟨258, true, (38479/125000)⟩⟩, ⟨.polynomial 112, [19, 62, 0, 14, 47], ⟨245, true, (226199/1000000)⟩⟩, ⟨.polynomial 11, [50, 38, 65, 12, 39], ⟨258, false, (4733/10000)⟩⟩]
def state44 : List Endpoint := [⟨258, false, (4733/10000)⟩, ⟨245, true, (226199/1000000)⟩, ⟨258, true, (38479/125000)⟩, ⟨356, true, (10197/62500)⟩, ⟨248, true, (40537/200000)⟩, ⟨358, true, (153613/1000000)⟩, ⟨138, true, (96761/500000)⟩, ⟨235, true, (101453/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 90, [17, 64, 5, 16, 49], ⟨345, true, (6227/40000)⟩⟩, ⟨.polynomial 113, [11, 16, 23, 7, 38], ⟨128, true, (59901/200000)⟩⟩, ⟨.polynomial 58, [23, 61, 26, 62, 30], ⟨127, true, (6273/25000)⟩⟩, ⟨.polynomial 13, [23, 63, 20, 65, 39], ⟨137, true, (3071/12500)⟩⟩, ⟨.polynomial 114, [41, 53, 10, 20, 21], ⟨148, false, (589013/1000000)⟩⟩, ⟨.polynomial 115, [22, 51, 11, 45, 54], ⟨136, true, (290631/1000000)⟩⟩, ⟨.polynomial 116, [68, 19, 21, 66, 42], ⟨178, true, (234231/1000000)⟩⟩, ⟨.polynomial 93, [10, 53, 39, 47, 38], ⟨568, true, (25717/125000)⟩⟩]
def state45 : List Endpoint := [⟨568, true, (25717/125000)⟩, ⟨178, true, (234231/1000000)⟩, ⟨136, true, (290631/1000000)⟩, ⟨148, false, (589013/1000000)⟩, ⟨137, true, (3071/12500)⟩, ⟨127, true, (6273/25000)⟩, ⟨128, true, (59901/200000)⟩, ⟨345, true, (6227/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 94, [2, 62, 40, 66, 35], ⟨369, true, (187873/1000000)⟩⟩, ⟨.polynomial 117, [49, 65, 1, 68, 36], ⟨567, true, (78011/500000)⟩⟩, ⟨.polynomial 60, [72, 22, 24, 70, 35], ⟨457, true, (109903/500000)⟩⟩, ⟨.polynomial 118, [56, 16, 34, 78, 11], ⟨38, true, (146893/1000000)⟩⟩, ⟨.polynomial 61, [79, 25, 10, 17, 12], ⟨138, true, (244153/1000000)⟩⟩, ⟨.polynomial 15, [78, 26, 0, 77, 8], ⟨358, true, (39157/250000)⟩⟩, ⟨.polynomial 119, [79, 7, 1, 28, 9], ⟨378, true, (90683/500000)⟩⟩, ⟨.polynomial 120, [28, 71, 7, 8, 45], ⟨168, true, (29683/125000)⟩⟩]
def state46 : List Endpoint := [⟨168, true, (29683/125000)⟩, ⟨378, true, (90683/500000)⟩, ⟨358, true, (39157/250000)⟩, ⟨138, true, (244153/1000000)⟩, ⟨38, true, (146893/1000000)⟩, ⟨457, true, (109903/500000)⟩, ⟨567, true, (78011/500000)⟩, ⟨369, true, (187873/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 121, [24, 74, 58, 7, 49], ⟨139, true, (129919/500000)⟩⟩, ⟨.polynomial 16, [38, 5, 30, 85, 19, 55, 69], ⟨128, true, (79201/250000)⟩⟩, ⟨.polynomial 122, [58, 85, 2, 25, 10, 28, 67], ⟨236, true, (66177/500000)⟩⟩, ⟨.polynomial 123, [79, 86, 12, 26, 31, 29, 68], ⟨237, true, (144911/1000000)⟩⟩, ⟨.polynomial 62, [35, 27, 7, 21, 85, 41, 57], ⟨258, true, (89611/250000)⟩⟩, ⟨.polynomial 124, [79, 28, 12, 42, 4, 87, 52], ⟨259, true, (602307/1000000)⟩⟩, ⟨.polynomial 18, [83, 1, 78, 23, 36, 88, 48], ⟨468, true, (7353/40000)⟩⟩, ⟨.polynomial 125, [82, 2, 79, 44, 16, 89, 50], ⟨257, true, (396059/1000000)⟩⟩]
def state47 : List Endpoint := [⟨257, true, (396059/1000000)⟩, ⟨468, true, (7353/40000)⟩, ⟨259, true, (602307/1000000)⟩, ⟨258, true, (89611/250000)⟩, ⟨237, true, (144911/1000000)⟩, ⟨236, true, (66177/500000)⟩, ⟨128, true, (79201/250000)⟩, ⟨139, true, (129919/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨257, true, (396059/1000000)⟩, ⟨468, true, (7353/40000)⟩, ⟨259, true, (602307/1000000)⟩, ⟨258, true, (89611/250000)⟩, ⟨237, true, (144911/1000000)⟩, ⟨236, true, (66177/500000)⟩, ⟨128, true, (79201/250000)⟩, ⟨378, true, (90683/500000)⟩, ⟨358, true, (39157/250000)⟩, ⟨138, true, (244153/1000000)⟩, ⟨457, true, (109903/500000)⟩, ⟨567, true, (78011/500000)⟩, ⟨568, true, (25717/125000)⟩, ⟨178, true, (234231/1000000)⟩, ⟨148, false, (589013/1000000)⟩, ⟨137, true, (3071/12500)⟩, ⟨127, true, (6273/25000)⟩, ⟨345, true, (6227/40000)⟩, ⟨356, true, (10197/62500)⟩, ⟨248, true, (40537/200000)⟩, ⟨235, true, (101453/500000)⟩, ⟨123, true, (75797/500000)⟩, ⟨189, true, (416313/1000000)⟩, ⟨478, true, (174161/500000)⟩, ⟨148, true, (98381/200000)⟩, ⟨145, true, (381507/1000000)⟩, ⟨135, true, (150239/200000)⟩, ⟨346, false, (4633/20000)⟩, ⟨347, true, (37951/100000)⟩, ⟨134, true, (109831/200000)⟩, ⟨125, true, (744329/1000000)⟩, ⟨257, false, (59/125)⟩, ⟨168, false, (156973/500000)⟩, ⟨267, false, (20411/100000)⟩, ⟨578, false, (495821/1000000)⟩, ⟨136, false, (366283/1000000)⟩, ⟨126, false, (2067/5000)⟩, ⟨135, false, (864371/1000000)⟩, ⟨134, false, (625649/1000000)⟩, ⟨156, true, (320959/1000000)⟩, ⟨247, true, (101171/250000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨125, false, (206839507189/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 23, 27, 28, 31, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 50, 51, 53, 54, 55, 58, 59, 61, 64, 67, 73, 74, 75, 77, 78, 79, 81, 83, 85, 86, 87, 88, 89, 90, 91] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 126, [48, 2, 46, 30, 47, 54, 31], ⟨169, true, (283657/1000000)⟩⟩, ⟨.polynomial 19, [46, 31, 23, 55, 0, 4, 43], ⟨168, true, (28191/100000)⟩⟩, ⟨.polynomial 127, [46, 56, 47, 2, 48, 5, 44], ⟨678, true, (106001/1000000)⟩⟩, ⟨.polynomial 128, [14, 9, 0, 33, 15, 19, 37], ⟨126, true, (72587/200000)⟩⟩, ⟨.polynomial 63, [21, 0, 29, 9, 33, 58, 41], ⟨246, true, (182867/1000000)⟩⟩, ⟨.polynomial 80, [29, 10, 14, 0, 58, 1, 43], ⟨268, true, (229371/1000000)⟩⟩, ⟨.polynomial 81, [31, 0, 30, 60, 58, 2, 47], ⟨246, true, (10119/50000)⟩⟩, ⟨.polynomial 129, [31, 11, 16, 47, 60, 23, 45], ⟨278, true, (61831/200000)⟩⟩]
def state48 : List Endpoint := [⟨278, true, (61831/200000)⟩, ⟨246, true, (10119/50000)⟩, ⟨268, true, (229371/1000000)⟩, ⟨246, true, (182867/1000000)⟩, ⟨126, true, (72587/200000)⟩, ⟨678, true, (106001/1000000)⟩, ⟨168, true, (28191/100000)⟩, ⟨169, true, (283657/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 130, [33, 0, 32, 8, 60, 24, 49], ⟨247, true, (407293/1000000)⟩⟩, ⟨.polynomial 97, [26, 15, 34, 64, 35, 28, 47], ⟨258, true, (378893/1000000)⟩⟩, ⟨.polynomial 131, [58, 18, 7, 36, 23, 28, 42], ⟨357, true, (421757/1000000)⟩⟩, ⟨.polynomial 132, [2, 20, 34, 32, 30, 26, 49], ⟨278, true, (32293/100000)⟩⟩, ⟨.polynomial 133, [46, 47, 23, 21, 9, 38, 27], ⟨568, false, (52011/200000)⟩⟩, ⟨.polynomial 134, [52, 68, 9, 21, 67, 22, 56], ⟨368, true, (132229/1000000)⟩⟩, ⟨.polynomial 135, [68, 38, 8, 39, 4, 65, 1], ⟨124, true, (20247/31250)⟩⟩, ⟨.polynomial 136, [12, 0, 3, 66, 9, 65, 48], ⟨148, true, (294063/500000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (294063/500000)⟩, ⟨124, true, (20247/31250)⟩, ⟨368, true, (132229/1000000)⟩, ⟨568, false, (52011/200000)⟩, ⟨278, true, (32293/100000)⟩, ⟨357, true, (421757/1000000)⟩, ⟨258, true, (378893/1000000)⟩, ⟨247, true, (407293/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨148, true, (294063/500000)⟩, ⟨124, true, (20247/31250)⟩, ⟨368, true, (132229/1000000)⟩, ⟨568, false, (52011/200000)⟩, ⟨278, true, (32293/100000)⟩, ⟨357, true, (421757/1000000)⟩, ⟨246, true, (10119/50000)⟩, ⟨268, true, (229371/1000000)⟩, ⟨678, true, (106001/1000000)⟩, ⟨168, true, (28191/100000)⟩, ⟨468, true, (7353/40000)⟩, ⟨237, true, (144911/1000000)⟩, ⟨236, true, (66177/500000)⟩, ⟨378, true, (90683/500000)⟩, ⟨358, true, (39157/250000)⟩, ⟨138, true, (244153/1000000)⟩, ⟨457, true, (109903/500000)⟩, ⟨148, false, (589013/1000000)⟩, ⟨356, true, (10197/62500)⟩, ⟨235, true, (101453/500000)⟩, ⟨123, true, (75797/500000)⟩, ⟨145, true, (381507/1000000)⟩, ⟨346, false, (4633/20000)⟩, ⟨347, true, (37951/100000)⟩, ⟨267, false, (20411/100000)⟩, ⟨578, false, (495821/1000000)⟩, ⟨126, false, (2067/5000)⟩, ⟨134, false, (625649/1000000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 9, 10, 13, 14, 17, 20, 21, 23, 24, 25, 26, 30, 34, 36, 37, 41, 43, 44, 49, 50, 52, 54, 65, 66, 67, 68, 69, 70, 71] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 136, [24, 17, 8, 1, 7, 29, 30], ⟨278, false, (324877/1000000)⟩⟩, ⟨.polynomial 136, [25, 18, 9, 2, 5, 31, 30], ⟨268, false, (115659/500000)⟩⟩, ⟨.polynomial 136, [26, 19, 10, 3, 6, 32, 9], ⟨147, false, (9379/100000)⟩⟩, ⟨.polynomial 99, [6, 30, 5, 24, 17, 33, 3], ⟨356, false, (33221/200000)⟩⟩, ⟨.polynomial 99, [22, 4, 6, 25, 18, 34, 31], ⟨568, true, (257279/1000000)⟩⟩, ⟨.polynomial 99, [23, 5, 7, 26, 19, 35, 8], ⟨134, true, (618971/1000000)⟩⟩, ⟨.polynomial 99, [9, 33, 24, 6, 8, 27, 36], ⟨358, false, (175301/1000000)⟩⟩, ⟨.polynomial 137, [32, 34, 0, 4, 20, 28, 7], ⟨357, false, (218881/500000)⟩⟩]
def state50 : List Endpoint := [⟨357, false, (218881/500000)⟩, ⟨358, false, (175301/1000000)⟩, ⟨134, true, (618971/1000000)⟩, ⟨568, true, (257279/1000000)⟩, ⟨356, false, (33221/200000)⟩, ⟨147, false, (9379/100000)⟩, ⟨268, false, (115659/500000)⟩, ⟨278, false, (324877/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 137, [13, 8, 21, 29, 1, 5, 35], ⟨578, true, (60097/125000)⟩⟩, ⟨.polynomial 138, [17, 3, 22, 39, 11, 38, 26], ⟨367, true, (80453/500000)⟩⟩, ⟨.polynomial 139, [18, 31, 1, 40, 5, 39, 27], ⟨567, true, (185189/1000000)⟩⟩, ⟨.polynomial 140, [31, 21, 26, 17, 45, 41, 33], ⟨128, true, (46367/125000)⟩⟩, ⟨.polynomial 141, [11, 34, 25, 18, 46, 40, 23], ⟨468, false, (206361/1000000)⟩⟩, ⟨.polynomial 142, [32, 41, 46, 36, 25, 29, 9], ⟨247, true, (50123/100000)⟩⟩, ⟨.polynomial 143, [23, 0, 2, 42, 12, 11, 40], ⟨478, true, (37277/100000)⟩⟩, ⟨.polynomial 144, [7, 2, 4, 47, 5, 46, 0], ⟨356, false, (31199/200000)⟩⟩]
def state51 : List Endpoint := [⟨356, false, (31199/200000)⟩, ⟨478, true, (37277/100000)⟩, ⟨247, true, (50123/100000)⟩, ⟨468, false, (206361/1000000)⟩, ⟨128, true, (46367/125000)⟩, ⟨567, true, (185189/1000000)⟩, ⟨367, true, (80453/500000)⟩, ⟨578, true, (60097/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  exact false_of_endpoints (index := areaIndex (3,5,6))
    (l := 34) (u := 0) (low := (10197/62500)) (high := (31199/200000))
    hstate51 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRmmppp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpppp
