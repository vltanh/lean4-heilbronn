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

/-! The scalar contradiction of the RE/SH route BoundsRmmpppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmpppmpp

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

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (6,8,5) true, Bracket.fact (6,2,8) true, Bracket.fact (6,0,8) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht11 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (6,3,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,3,8,9⟩) ht20
      (by decide : Plucker.infer ⟨6,0,3,8,9⟩ tb20 = some (Bracket.fact (6,3,9) false))
  let tb21 := (Bracket.fact (6,3,9) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (669597682797/1000000000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨148, false, (178966710533/250000000000)⟩, ⟨458, false, (47347074973/125000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨349, false, (12589411207/15625000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨19, false, (51434433739/125000000000)⟩, ⟨58, false, (218733/250000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (867571/1000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (86942015501/200000000000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (33904879777/100000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (33690447573/100000000000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,5,9) true (11618/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((11618/15625))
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
    cap_seed hs (0,4,1) true (374933/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((374933/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,5) true (867571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((867571/1000000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (91819364747/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-91819364747/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (43727010897/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-43727010897/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (81111922181/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-81111922181/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(1,[14, 469]), (-1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(1,[135, 568]), (-1,[356, 158]), (-1,[358, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (1,[69, 479]), (-1,[79, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 1 6 8 9
def clause : Clause := [[(1,[168, 359]), (-1,[689, 135]), (-1,[189, 356]), (-1,[169, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 9 0 2 5 6
def clause : Clause := [[(-1,[25, 469]), (-1,[256, 49]), (1,[56, 249]), (-1,[26, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(-1,[34, 689]), (1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(-1,[135, 689]), (1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 8 9 0 4 1 6
def clause : Clause := [[(-1,[14, 689]), (-1,[146, 89]), (1,[16, 489]), (-1,[46, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 8 9 3 5 1 6
def clause : Clause := [[(-1,[135, 689]), (-1,[156, 389]), (1,[136, 589]), (-1,[356, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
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
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,0,6,7,9⟩
def clause : Clause := [[(-1,[46, 479]), (1,[47, 469]), (-1,[49, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 1 3 5 6 9
def clause : Clause := [[(-1,[356, 149]), (1,[569, 134]), (-1,[369, 145]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(-1,[356, 148]), (1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (-1,[157, 489]), (-1,[147, 589]), (1,[457, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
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
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 72, 40], ⟨69, false, (651777/1000000)⟩⟩, ⟨.polynomial 1, [3, 39, 34], ⟨168, false, (453213/1000000)⟩⟩, ⟨.polynomial 2, [4, 39, 34], ⟨178, false, (453213/1000000)⟩⟩, ⟨.polynomial 3, [85, 73, 82, 78, 25], ⟨13, true, (117869/1000000)⟩⟩, ⟨.polynomial 4, [86, 57, 0, 67, 25], ⟨123, true, (112299/1000000)⟩⟩, ⟨.polynomial 5, [0, 56, 67, 58, 19], ⟨138, true, (6303/62500)⟩⟩, ⟨.polynomial 6, [87, 46, 78, 66, 24], ⟨246, true, (95047/1000000)⟩⟩, ⟨.polynomial 7, [79, 50, 78, 52, 26], ⟨469, true, (120673/1000000)⟩⟩]
def state0 : List Endpoint := [⟨469, true, (120673/1000000)⟩, ⟨246, true, (95047/1000000)⟩, ⟨138, true, (6303/62500)⟩, ⟨123, true, (112299/1000000)⟩, ⟨13, true, (117869/1000000)⟩, ⟨178, false, (453213/1000000)⟩, ⟨168, false, (453213/1000000)⟩, ⟨69, false, (651777/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 44, 59, 46, 17], ⟨568, true, (104301/1000000)⟩⟩, ⟨.polynomial 9, [64, 46, 62, 53, 16], ⟨137, true, (46423/250000)⟩⟩, ⟨.polynomial 10, [48, 34, 1, 39, 8], ⟨569, true, (121459/1000000)⟩⟩, ⟨.polynomial 11, [55, 43, 50, 48, 8], ⟨457, true, (57251/500000)⟩⟩, ⟨.polynomial 12, [66, 48, 6, 59, 17], ⟨358, true, (5163/50000)⟩⟩, ⟨.polynomial 13, [84, 38, 78, 5, 12], ⟨479, true, (116243/1000000)⟩⟩, ⟨.polynomial 14, [77, 86, 66, 95, 73, 90, 34], ⟨236, true, (24441/250000)⟩⟩, ⟨.polynomial 15, [39, 68, 42, 67, 44, 2, 23], ⟨168, true, (40111/250000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (40111/250000)⟩, ⟨236, true, (24441/250000)⟩, ⟨479, true, (116243/1000000)⟩, ⟨358, true, (5163/50000)⟩, ⟨457, true, (57251/500000)⟩, ⟨569, true, (121459/1000000)⟩, ⟨137, true, (46423/250000)⟩, ⟨568, true, (104301/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [41, 89, 81, 61, 82, 60, 20], ⟨67, true, (111887/1000000)⟩⟩, ⟨.polynomial 17, [42, 78, 74, 62, 75, 61, 21], ⟨267, true, (3571/25000)⟩⟩, ⟨.polynomial 18, [98, 10, 77, 89, 96, 64, 30], ⟨56, true, (1682/15625)⟩⟩, ⟨.polynomial 19, [99, 5, 88, 79, 96, 65, 37], ⟨257, true, (6977/62500)⟩⟩, ⟨.polynomial 20, [73, 46, 14, 54, 7, 50, 22], ⟨367, true, (20243/200000)⟩⟩, ⟨.polynomial 21, [97, 45, 92, 71, 95, 62, 31], ⟨68, true, (75893/500000)⟩⟩, ⟨.polynomial 22, [75, 46, 16, 11, 9, 51, 24], ⟨369, true, (127967/1000000)⟩⟩, ⟨.polynomial 23, [96, 47, 68, 87, 95, 50, 26], ⟨16, true, (62771/500000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (62771/500000)⟩, ⟨369, true, (127967/1000000)⟩, ⟨68, true, (75893/500000)⟩, ⟨367, true, (20243/200000)⟩, ⟨257, true, (6977/62500)⟩, ⟨56, true, (1682/15625)⟩, ⟨267, true, (3571/25000)⟩, ⟨67, true, (111887/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 48, 62, 73, 76, 51, 25], ⟨136, true, (173889/1000000)⟩⟩, ⟨.polynomial 25, [97, 6, 73], ⟨45, true, (18353/62500)⟩⟩, ⟨.polynomial 26, [98, 2, 71], ⟨14, true, (155771/500000)⟩⟩, ⟨.polynomial 27, [99, 10, 69], ⟨47, true, (297887/1000000)⟩⟩, ⟨.polynomial 28, [11, 93, 53], ⟨69, true, (297887/1000000)⟩⟩, ⟨.polynomial 29, [14, 88, 81], ⟨235, true, (70941/250000)⟩⟩, ⟨.polynomial 30, [23, 12, 72], ⟨247, true, (330887/1000000)⟩⟩, ⟨.polynomial 31, [13, 88, 56], ⟨269, true, (8221/25000)⟩⟩]
def state3 : List Endpoint := [⟨269, true, (8221/25000)⟩, ⟨247, true, (330887/1000000)⟩, ⟨235, true, (70941/250000)⟩, ⟨69, true, (297887/1000000)⟩, ⟨47, true, (297887/1000000)⟩, ⟨14, true, (155771/500000)⟩, ⟨45, true, (18353/62500)⟩, ⟨136, true, (173889/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨269, true, (8221/25000)⟩, ⟨247, true, (330887/1000000)⟩, ⟨235, true, (70941/250000)⟩, ⟨69, true, (297887/1000000)⟩, ⟨47, true, (297887/1000000)⟩, ⟨14, true, (155771/500000)⟩, ⟨45, true, (18353/62500)⟩, ⟨136, true, (173889/1000000)⟩, ⟨369, true, (127967/1000000)⟩, ⟨68, true, (75893/500000)⟩, ⟨367, true, (20243/200000)⟩, ⟨257, true, (6977/62500)⟩, ⟨56, true, (1682/15625)⟩, ⟨67, true, (111887/1000000)⟩, ⟨168, true, (40111/250000)⟩, ⟨479, true, (116243/1000000)⟩, ⟨358, true, (5163/50000)⟩, ⟨457, true, (57251/500000)⟩, ⟨569, true, (121459/1000000)⟩, ⟨137, true, (46423/250000)⟩, ⟨568, true, (104301/1000000)⟩, ⟨138, true, (6303/62500)⟩, ⟨123, true, (112299/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨148, false, (178966710533/250000000000)⟩, ⟨458, false, (47347074973/125000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨259, false, (11618/15625)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨19, false, (51434433739/125000000000)⟩, ⟨58, false, (218733/250000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 26, 27, 32, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 57, 58, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 84, 85, 86, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 102, 103, 104, 108, 109, 111, 113, 114] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [30, 19, 52], ⟨357, false, (588879/1000000)⟩⟩, ⟨.polynomial 33, [63, 11, 50], ⟨357, true, (57443/200000)⟩⟩, ⟨.polynomial 34, [19, 59, 54], ⟨145, true, (150251/500000)⟩⟩, ⟨.polynomial 35, [61, 58, 17], ⟨148, true, (86611/250000)⟩⟩, ⟨.polynomial 36, [61, 19, 49], ⟨149, true, (302243/1000000)⟩⟩, ⟨.polynomial 37, [29, 25, 19], ⟨156, false, (140117/250000)⟩⟩, ⟨.polynomial 38, [26, 24, 48], ⟨589, true, (7969/25000)⟩⟩, ⟨.polynomial 39, [82, 1], ⟨16, true, (25229/200000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (25229/200000)⟩, ⟨589, true, (7969/25000)⟩, ⟨156, false, (140117/250000)⟩, ⟨149, true, (302243/1000000)⟩, ⟨148, true, (86611/250000)⟩, ⟨145, true, (150251/500000)⟩, ⟨357, true, (57443/200000)⟩, ⟨357, false, (588879/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [83], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 41, [6], ⟨134, false, (349749/500000)⟩⟩, ⟨.polynomial 42, [73], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [50, 69, 3, 88, 49, 83], ⟨69, false, (618437/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [51, 70, 4, 89, 88, 7], ⟨469, true, (30889/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [52, 71, 5, 90, 48, 38], ⟨169, false, (457921/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [52, 1, 17, 91, 95, 82], ⟨246, true, (25241/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [53, 2, 18, 92, 52, 43, 65], ⟨156, false, (537701/1000000)⟩⟩]
def state5 : List Endpoint := [⟨156, false, (537701/1000000)⟩, ⟨246, true, (25241/250000)⟩, ⟨169, false, (457921/1000000)⟩, ⟨469, true, (30889/250000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (349749/500000)⟩, ⟨13, true, (279/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 36, 25, 28, 98, 18, 86], ⟨236, true, (63047/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [5, 60, 88, 30, 23, 78, 76], ⟨457, true, (123173/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [6, 61, 89, 31, 94, 5], ⟨479, true, (122943/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [52, 80, 86, 4, 98, 23, 93], ⟨67, true, (24123/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [53, 81, 87, 5, 90, 84, 36], ⟨368, true, (94501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [53, 8, 21, 6, 101, 26, 93], ⟨16, true, (175039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [54, 3, 88, 23, 103, 60], ⟨47, false, (152121/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [54, 71, 89, 34, 103, 98, 95], ⟨17, true, (14533/125000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (14533/125000)⟩, ⟨47, false, (152121/250000)⟩, ⟨16, true, (175039/1000000)⟩, ⟨368, true, (94501/1000000)⟩, ⟨67, true, (24123/200000)⟩, ⟨479, true, (122943/1000000)⟩, ⟨457, true, (123173/1000000)⟩, ⟨236, true, (63047/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [54, 77, 31, 86, 40, 75], ⟨568, true, (107601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [24, 74, 35, 87, 89, 85, 79], ⟨468, true, (61187/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [54, 78, 83, 8, 15, 16], ⟨347, false, (259841/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [55, 79, 84, 9, 92, 57], ⟨357, false, (140081/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [56, 80, 85, 10, 55, 54], ⟨478, false, (271319/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [57, 81, 86, 11, 89, 53], ⟨578, false, (538389/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [58, 82, 87, 12, 26, 81], ⟨178, true, (171171/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,9, false⟩, [2, 75, 5, 87, 90, 79, 24], ⟨569, true, (131691/1000000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (131691/1000000)⟩, ⟨178, true, (171171/1000000)⟩, ⟨578, false, (538389/1000000)⟩, ⟨478, false, (271319/500000)⟩, ⟨357, false, (140081/250000)⟩, ⟨347, false, (259841/500000)⟩, ⟨468, true, (61187/500000)⟩, ⟨568, true, (107601/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨569, true, (131691/1000000)⟩, ⟨178, true, (171171/1000000)⟩, ⟨578, false, (538389/1000000)⟩, ⟨357, false, (140081/250000)⟩, ⟨347, false, (259841/500000)⟩, ⟨468, true, (61187/500000)⟩, ⟨568, true, (107601/1000000)⟩, ⟨17, true, (14533/125000)⟩, ⟨47, false, (152121/250000)⟩, ⟨16, true, (175039/1000000)⟩, ⟨368, true, (94501/1000000)⟩, ⟨67, true, (24123/200000)⟩, ⟨479, true, (122943/1000000)⟩, ⟨236, true, (63047/500000)⟩, ⟨156, false, (537701/1000000)⟩, ⟨246, true, (25241/250000)⟩, ⟨169, false, (457921/1000000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (349749/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨145, true, (150251/500000)⟩, ⟨357, true, (57443/200000)⟩, ⟨269, true, (8221/25000)⟩, ⟨235, true, (70941/250000)⟩, ⟨369, true, (127967/1000000)⟩, ⟨367, true, (20243/200000)⟩, ⟨168, true, (40111/250000)⟩, ⟨358, true, (5163/50000)⟩, ⟨137, true, (46423/250000)⟩, ⟨138, true, (6303/62500)⟩, ⟨123, true, (112299/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 29, 30, 32, 34, 40, 42, 46, 48, 51, 53, 54, 55, 56, 57, 60, 61, 62, 64, 65, 66, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 112, 113, 114] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [14, 49, 50, 53, 24, 31, 13], ⟨237, true, (144341/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [3, 47, 7, 51, 25, 0, 69], ⟨236, true, (34053/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [4, 48, 8, 52, 63, 31, 32], ⟨136, true, (27533/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [19, 48, 50, 52, 24, 62, 60], ⟨457, true, (135141/1000000)⟩⟩, ⟨.polynomial 43, [78, 13, 60], ⟨14, true, (361039/1000000)⟩⟩, ⟨.polynomial 44, [77, 12, 58], ⟨15, true, (37783/125000)⟩⟩, ⟨.polynomial 45, [17, 75, 51], ⟨69, true, (61323/200000)⟩⟩, ⟨.polynomial 46, [5, 72, 67], ⟨235, true, (80553/250000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (80553/250000)⟩, ⟨69, true, (61323/200000)⟩, ⟨15, true, (37783/125000)⟩, ⟨14, true, (361039/1000000)⟩, ⟨457, true, (135141/1000000)⟩, ⟨136, true, (27533/125000)⟩, ⟨236, true, (34053/250000)⟩, ⟨237, true, (144341/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [68, 33, 8], ⟨359, true, (176329/500000)⟩⟩, ⟨.polynomial 48, [5, 64, 62], ⟨145, true, (321141/1000000)⟩⟩, ⟨.polynomial 49, [66, 15, 37], ⟨148, true, (187909/500000)⟩⟩, ⟨.polynomial 50, [66, 23, 58], ⟨149, true, (308943/1000000)⟩⟩, ⟨.polynomial 51, [66, 17, 58], ⟨478, true, (154187/500000)⟩⟩, ⟨.polynomial 52, [14, 60, 56], ⟨189, true, (357171/1000000)⟩⟩, ⟨.polynomial 4, [92, 75, 34, 6, 56], ⟨123, true, (178013/1000000)⟩⟩, ⟨.polynomial 5, [0, 43, 83, 76, 55], ⟨138, true, (111523/1000000)⟩⟩]
def state9 : List Endpoint := [⟨138, true, (111523/1000000)⟩, ⟨123, true, (178013/1000000)⟩, ⟨189, true, (357171/1000000)⟩, ⟨478, true, (154187/500000)⟩, ⟨149, true, (308943/1000000)⟩, ⟨148, true, (187909/500000)⟩, ⟨145, true, (321141/1000000)⟩, ⟨359, true, (176329/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [79, 0, 78, 77, 35], ⟨358, true, (56691/500000)⟩⟩, ⟨.polynomial 54, [91, 29, 90, 71, 25], ⟨469, true, (6243/50000)⟩⟩, ⟨.polynomial 13, [91, 63, 87, 0, 35], ⟨479, true, (123139/1000000)⟩⟩, ⟨.polynomial 15, [63, 80, 5, 79, 67, 2, 55], ⟨168, true, (174019/1000000)⟩⟩, ⟨.polynomial 55, [10, 30, 9, 80, 78, 17, 53], ⟨346, true, (103953/1000000)⟩⟩, ⟨.polynomial 16, [66, 16, 90, 77, 14, 76, 55], ⟨67, true, (130733/1000000)⟩⟩, ⟨.polynomial 17, [67, 89, 86, 78, 45, 77, 56], ⟨267, true, (75703/500000)⟩⟩, ⟨.polynomial 56, [83, 78, 49, 13, 45, 79, 42], ⟨567, true, (48509/500000)⟩⟩]
def state10 : List Endpoint := [⟨567, true, (48509/500000)⟩, ⟨267, true, (75703/500000)⟩, ⟨67, true, (130733/1000000)⟩, ⟨346, true, (103953/1000000)⟩, ⟨168, true, (174019/1000000)⟩, ⟨479, true, (123139/1000000)⟩, ⟨469, true, (6243/50000)⟩, ⟨358, true, (56691/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [84, 12, 49, 14, 15, 80, 43], ⟨569, true, (146711/1000000)⟩⟩, ⟨.polynomial 20, [86, 71, 9, 1, 8, 74, 58], ⟨367, true, (104101/1000000)⟩⟩, ⟨.polynomial 22, [87, 70, 10, 1, 9, 74, 59], ⟨369, true, (136373/1000000)⟩⟩, ⟨.polynomial 28, [5, 96, 72], ⟨69, true, (316733/1000000)⟩⟩, ⟨.polynomial 30, [43, 5, 82], ⟨247, true, (34537/100000)⟩⟩, ⟨.polynomial 31, [6, 93, 74], ⟨269, true, (168703/500000)⟩⟩, ⟨.polynomial 33, [90, 4, 6], ⟨357, true, (294119/1000000)⟩⟩, ⟨.polynomial 58, [91, 4, 6], ⟨359, true, (94021/250000)⟩⟩]
def state11 : List Endpoint := [⟨359, true, (94021/250000)⟩, ⟨357, true, (294119/1000000)⟩, ⟨269, true, (168703/500000)⟩, ⟨247, true, (34537/100000)⟩, ⟨69, true, (316733/1000000)⟩, ⟨369, true, (136373/1000000)⟩, ⟨367, true, (104101/1000000)⟩, ⟨569, true, (146711/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨359, true, (94021/250000)⟩, ⟨357, true, (294119/1000000)⟩, ⟨269, true, (168703/500000)⟩, ⟨247, true, (34537/100000)⟩, ⟨69, true, (316733/1000000)⟩, ⟨369, true, (136373/1000000)⟩, ⟨367, true, (104101/1000000)⟩, ⟨567, true, (48509/500000)⟩, ⟨67, true, (130733/1000000)⟩, ⟨346, true, (103953/1000000)⟩, ⟨168, true, (174019/1000000)⟩, ⟨479, true, (123139/1000000)⟩, ⟨358, true, (56691/500000)⟩, ⟨138, true, (111523/1000000)⟩, ⟨123, true, (178013/1000000)⟩, ⟨478, true, (154187/500000)⟩, ⟨145, true, (321141/1000000)⟩, ⟨235, true, (80553/250000)⟩, ⟨15, true, (37783/125000)⟩, ⟨14, true, (361039/1000000)⟩, ⟨457, true, (135141/1000000)⟩, ⟨136, true, (27533/125000)⟩, ⟨578, false, (538389/1000000)⟩, ⟨357, false, (140081/250000)⟩, ⟨347, false, (259841/500000)⟩, ⟨468, true, (61187/500000)⟩, ⟨47, false, (152121/250000)⟩, ⟨169, false, (457921/1000000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨137, true, (46423/250000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 15, 16, 17, 19, 22, 24, 26, 27, 28, 29, 34, 35, 36, 37, 40, 48, 49, 50, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [54, 25, 10], ⟨148, true, (389393/1000000)⟩⟩, ⟨.polynomial 59, [52, 8, 49], ⟨156, true, (141509/500000)⟩⟩, ⟨.polynomial 40, [20], ⟨13, true, (37783/125000)⟩⟩, ⟨.polynomial 41, [19], ⟨134, false, (678859/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [30, 56, 12, 76, 75, 15], ⟨469, true, (12489/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [45, 0, 9, 77, 80, 69], ⟨246, true, (50611/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [34, 50, 73, 14, 77, 1], ⟨479, true, (123143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [45, 64, 70, 1, 73, 67, 19], ⟨368, true, (9599/100000)⟩⟩]
def state12 : List Endpoint := [⟨368, true, (9599/100000)⟩, ⟨479, true, (123143/1000000)⟩, ⟨246, true, (50611/500000)⟩, ⟨469, true, (12489/100000)⟩, ⟨134, false, (678859/1000000)⟩, ⟨13, true, (37783/125000)⟩, ⟨156, true, (141509/500000)⟩, ⟨148, true, (389393/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [45, 1, 70, 11, 83, 48], ⟨47, false, (121651/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [46, 2, 71, 12, 83, 28, 77], ⟨17, true, (7591/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [34, 62, 16, 19, 7, 29, 0], ⟨16, true, (40361/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [47, 9, 32, 69, 23, 61], ⟨568, true, (111381/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [35, 19, 18, 70, 72, 68, 27], ⟨468, true, (64373/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [47, 64, 66, 33, 42, 9], ⟨347, false, (252917/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [48, 65, 67, 34, 13, 64], ⟨178, true, (44559/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [47, 25, 3, 13, 32, 29, 81], ⟨236, true, (15281/100000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (15281/100000)⟩, ⟨178, true, (44559/250000)⟩, ⟨347, false, (252917/500000)⟩, ⟨468, true, (64373/500000)⟩, ⟨568, true, (111381/1000000)⟩, ⟨16, true, (40361/200000)⟩, ⟨17, true, (7591/62500)⟩, ⟨47, false, (121651/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [38, 61, 4, 23, 75, 46, 29], ⟨136, true, (113741/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [44, 61, 63, 65, 33, 74, 72], ⟨457, true, (139333/1000000)⟩⟩, ⟨.polynomial 43, [90, 7, 72], ⟨14, true, (77561/200000)⟩⟩, ⟨.polynomial 44, [89, 9, 70], ⟨15, true, (4804/15625)⟩⟩, ⟨.polynomial 46, [4, 83, 78], ⟨235, true, (33881/100000)⟩⟩, ⟨.polynomial 48, [3, 74, 72], ⟨145, true, (325333/1000000)⟩⟩, ⟨.polynomial 49, [76, 9, 32], ⟨148, true, (79153/200000)⟩⟩, ⟨.polynomial 50, [76, 16, 69], ⟨149, true, (309143/1000000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (309143/1000000)⟩, ⟨148, true, (79153/200000)⟩, ⟨145, true, (325333/1000000)⟩, ⟨235, true, (33881/100000)⟩, ⟨15, true, (4804/15625)⟩, ⟨14, true, (77561/200000)⟩, ⟨457, true, (139333/1000000)⟩, ⟨136, true, (113741/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 51, [76, 11, 69], ⟨478, true, (157373/500000)⟩⟩, ⟨.polynomial 52, [10, 71, 67], ⟨189, true, (91059/250000)⟩⟩, ⟨.polynomial 4, [102, 85, 23, 5, 67], ⟨123, true, (48109/250000)⟩⟩, ⟨.polynomial 5, [0, 39, 93, 86, 66], ⟨138, true, (58073/500000)⟩⟩, ⟨.polynomial 53, [89, 0, 88, 87, 24], ⟨358, true, (117731/1000000)⟩⟩, ⟨.polynomial 54, [101, 22, 100, 81, 20], ⟨469, true, (62469/500000)⟩⟩, ⟨.polynomial 13, [101, 74, 97, 0, 58], ⟨479, true, (123151/1000000)⟩⟩, ⟨.polynomial 15, [74, 90, 5, 89, 78, 2, 66], ⟨168, true, (88267/500000)⟩⟩]
def state15 : List Endpoint := [⟨168, true, (88267/500000)⟩, ⟨479, true, (123151/1000000)⟩, ⟨469, true, (62469/500000)⟩, ⟨358, true, (117731/1000000)⟩, ⟨138, true, (58073/500000)⟩, ⟨123, true, (48109/250000)⟩, ⟨189, true, (91059/250000)⟩, ⟨478, true, (157373/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨168, true, (88267/500000)⟩, ⟨479, true, (123151/1000000)⟩, ⟨358, true, (117731/1000000)⟩, ⟨138, true, (58073/500000)⟩, ⟨123, true, (48109/250000)⟩, ⟨478, true, (157373/500000)⟩, ⟨149, true, (309143/1000000)⟩, ⟨148, true, (79153/200000)⟩, ⟨145, true, (325333/1000000)⟩, ⟨235, true, (33881/100000)⟩, ⟨15, true, (4804/15625)⟩, ⟨14, true, (77561/200000)⟩, ⟨457, true, (139333/1000000)⟩, ⟨136, true, (113741/500000)⟩, ⟨347, false, (252917/500000)⟩, ⟨468, true, (64373/500000)⟩, ⟨47, false, (121651/200000)⟩, ⟨368, true, (9599/100000)⟩, ⟨246, true, (50611/500000)⟩, ⟨134, false, (678859/1000000)⟩, ⟨13, true, (37783/125000)⟩, ⟨359, true, (94021/250000)⟩, ⟨357, true, (294119/1000000)⟩, ⟨269, true, (168703/500000)⟩, ⟨369, true, (136373/1000000)⟩, ⟨367, true, (104101/1000000)⟩, ⟨578, false, (538389/1000000)⟩, ⟨357, false, (140081/250000)⟩, ⟨169, false, (457921/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨137, true, (46423/250000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 23, 24, 26, 28, 29, 32, 33, 34, 37, 38, 54, 55, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 55, [8, 17, 7, 58, 56, 13, 32], ⟨346, true, (54041/500000)⟩⟩, ⟨.polynomial 17, [45, 66, 63, 55, 24, 54, 34], ⟨267, true, (76439/500000)⟩⟩, ⟨.polynomial 56, [60, 55, 27, 10, 24, 56, 21], ⟨567, true, (51461/500000)⟩⟩, ⟨.polynomial 60, [61, 10, 20, 11, 5, 57, 22], ⟨568, true, (116347/1000000)⟩⟩, ⟨.polynomial 57, [62, 10, 28, 12, 25, 58, 23], ⟨569, true, (159227/1000000)⟩⟩, ⟨.polynomial 61, [78, 53, 16, 30, 25, 57, 24], ⟨67, true, (139801/1000000)⟩⟩, ⟨.polynomial 20, [65, 51, 9, 3, 8, 54, 38], ⟨367, true, (52983/500000)⟩⟩, ⟨.polynomial 22, [66, 50, 10, 2, 9, 54, 39], ⟨369, true, (140427/1000000)⟩⟩]
def state16 : List Endpoint := [⟨369, true, (140427/1000000)⟩, ⟨367, true, (52983/500000)⟩, ⟨67, true, (139801/1000000)⟩, ⟨569, true, (159227/1000000)⟩, ⟨568, true, (116347/1000000)⟩, ⟨567, true, (51461/500000)⟩, ⟨267, true, (76439/500000)⟩, ⟨346, true, (54041/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [2, 75, 52], ⟨69, true, (325801/1000000)⟩⟩, ⟨.polynomial 30, [27, 7, 61], ⟨247, true, (3471/10000)⟩⟩, ⟨.polynomial 31, [8, 72, 54], ⟨269, true, (169439/500000)⟩⟩, ⟨.polynomial 33, [69, 4, 8], ⟨357, true, (4717/15625)⟩⟩, ⟨.polynomial 58, [70, 4, 7], ⟨359, true, (196327/500000)⟩⟩, ⟨.polynomial 35, [67, 28, 13], ⟨148, true, (9957/25000)⟩⟩, ⟨.polynomial 36, [67, 15, 60], ⟨149, true, (309151/1000000)⟩⟩, ⟨.polynomial 59, [66, 12, 63], ⟨156, true, (144461/500000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (144461/500000)⟩, ⟨149, true, (309151/1000000)⟩, ⟨148, true, (9957/25000)⟩, ⟨359, true, (196327/500000)⟩, ⟨357, true, (4717/15625)⟩, ⟨269, true, (169439/500000)⟩, ⟨247, true, (3471/10000)⟩, ⟨69, true, (325801/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [12, 11, 59], ⟨589, true, (184287/500000)⟩⟩, ⟨.polynomial 40, [27], ⟨13, true, (4804/15625)⟩⟩, ⟨.polynomial 41, [26], ⟨134, false, (674667/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [35, 71, 13, 91, 90, 20], ⟨469, true, (124939/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [60, 0, 11, 92, 95, 84], ⟨246, true, (6327/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [59, 78, 84, 0, 87, 81, 23], ⟨368, true, (24157/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [59, 23, 84, 12, 96, 33, 90], ⟨17, true, (62149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [37, 75, 16, 22, 5, 34, 0], ⟨16, true, (213173/1000000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (213173/1000000)⟩, ⟨17, true, (62149/500000)⟩, ⟨368, true, (24157/250000)⟩, ⟨246, true, (6327/62500)⟩, ⟨469, true, (124939/1000000)⟩, ⟨134, false, (674667/1000000)⟩, ⟨13, true, (4804/15625)⟩, ⟨589, true, (184287/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [51, 21, 17, 82, 84, 80, 29], ⟨468, true, (32451/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [59, 76, 78, 37, 54, 6], ⟨347, false, (503021/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [60, 77, 79, 38, 12, 76], ⟨178, true, (179699/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [59, 27, 23, 11, 36, 31, 93], ⟨236, true, (39901/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [54, 73, 24, 25, 87, 58, 31], ⟨136, true, (14437/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [57, 73, 75, 77, 37, 86, 84], ⟨457, true, (17523/125000)⟩⟩, ⟨.polynomial 43, [102, 6, 84], ⟨14, true, (399173/1000000)⟩⟩, ⟨.polynomial 44, [101, 8, 82], ⟨15, true, (155149/500000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (155149/500000)⟩, ⟨14, true, (399173/1000000)⟩, ⟨457, true, (17523/125000)⟩, ⟨136, true, (14437/62500)⟩, ⟨236, true, (39901/250000)⟩, ⟨178, true, (179699/1000000)⟩, ⟨347, false, (503021/1000000)⟩, ⟨468, true, (32451/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨15, true, (155149/500000)⟩, ⟨14, true, (399173/1000000)⟩, ⟨457, true, (17523/125000)⟩, ⟨136, true, (14437/62500)⟩, ⟨236, true, (39901/250000)⟩, ⟨178, true, (179699/1000000)⟩, ⟨347, false, (503021/1000000)⟩, ⟨468, true, (32451/250000)⟩, ⟨368, true, (24157/250000)⟩, ⟨246, true, (6327/62500)⟩, ⟨469, true, (124939/1000000)⟩, ⟨134, false, (674667/1000000)⟩, ⟨13, true, (4804/15625)⟩, ⟨589, true, (184287/500000)⟩, ⟨149, true, (309151/1000000)⟩, ⟨359, true, (196327/500000)⟩, ⟨357, true, (4717/15625)⟩, ⟨269, true, (169439/500000)⟩, ⟨369, true, (140427/1000000)⟩, ⟨367, true, (52983/500000)⟩, ⟨168, true, (88267/500000)⟩, ⟨479, true, (123151/1000000)⟩, ⟨358, true, (117731/1000000)⟩, ⟨578, false, (538389/1000000)⟩, ⟨357, false, (140081/250000)⟩, ⟨345, false, (153/500)⟩, ⟨137, true, (46423/250000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 24, 25, 32, 33, 34, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [4, 57, 52], ⟨235, true, (86401/250000)⟩⟩, ⟨.polynomial 48, [3, 49, 47], ⟨145, true, (40773/125000)⟩⟩, ⟨.polynomial 49, [51, 9, 22], ⟨148, true, (199669/500000)⟩⟩, ⟨.polynomial 51, [50, 10, 43], ⟨478, true, (78951/250000)⟩⟩, ⟨.polynomial 62, [11, 14, 42], ⟨489, true, (347743/1000000)⟩⟩, ⟨.polynomial 52, [10, 46, 42], ⟨189, true, (365699/1000000)⟩⟩, ⟨.polynomial 4, [74, 59, 18, 5, 42], ⟨123, true, (196871/1000000)⟩⟩, ⟨.polynomial 5, [0, 29, 66, 60, 42], ⟨138, true, (58987/500000)⟩⟩]
def state20 : List Endpoint := [⟨138, true, (58987/500000)⟩, ⟨123, true, (196871/1000000)⟩, ⟨189, true, (365699/1000000)⟩, ⟨489, true, (347743/1000000)⟩, ⟨478, true, (78951/250000)⟩, ⟨148, true, (199669/500000)⟩, ⟨145, true, (40773/125000)⟩, ⟨235, true, (86401/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [63, 0, 62, 61, 19], ⟨358, true, (118821/1000000)⟩⟩, ⟨.polynomial 15, [47, 62, 3, 61, 51, 0, 40], ⟨168, true, (88563/500000)⟩⟩, ⟨.polynomial 55, [8, 18, 7, 62, 60, 13, 38], ⟨346, true, (109231/1000000)⟩⟩, ⟨.polynomial 17, [50, 69, 67, 60, 28, 59, 40], ⟨267, true, (153131/1000000)⟩⟩, ⟨.polynomial 56, [64, 60, 31, 10, 28, 61, 23], ⟨567, true, (21133/200000)⟩⟩, ⟨.polynomial 60, [65, 10, 21, 11, 4, 62, 24], ⟨568, true, (118143/1000000)⟩⟩, ⟨.polynomial 57, [66, 28, 32, 12, 29, 63, 25], ⟨569, true, (164633/1000000)⟩⟩, ⟨.polynomial 20, [68, 55, 7, 2, 6, 58, 43], ⟨367, true, (106709/1000000)⟩⟩]
def state21 : List Endpoint := [⟨367, true, (106709/1000000)⟩, ⟨569, true, (164633/1000000)⟩, ⟨568, true, (118143/1000000)⟩, ⟨567, true, (21133/200000)⟩, ⟨267, true, (153131/1000000)⟩, ⟨346, true, (109231/1000000)⟩, ⟨168, true, (88563/500000)⟩, ⟨358, true, (118821/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [69, 54, 8, 1, 7, 58, 44], ⟨369, true, (141921/1000000)⟩⟩, ⟨.polynomial 63, [15, 54, 63, 12, 65, 30, 44], ⟨457, true, (140511/1000000)⟩⟩, ⟨.polynomial 30, [27, 6, 65], ⟨247, true, (347363/1000000)⟩⟩, ⟨.polynomial 31, [7, 75, 58], ⟨269, true, (339131/1000000)⟩⟩, ⟨.polynomial 33, [72, 4, 7], ⟨357, true, (152687/500000)⟩⟩, ⟨.polynomial 58, [73, 4, 6], ⟨359, true, (199777/500000)⟩⟩, ⟨.polynomial 34, [4, 70, 68], ⟨145, true, (326511/1000000)⟩⟩, ⟨.polynomial 35, [72, 30, 13], ⟨148, true, (39993/100000)⟩⟩]
def state22 : List Endpoint := [⟨148, true, (39993/100000)⟩, ⟨145, true, (326511/1000000)⟩, ⟨359, true, (199777/500000)⟩, ⟨357, true, (152687/500000)⟩, ⟨269, true, (339131/1000000)⟩, ⟨247, true, (347363/1000000)⟩, ⟨457, true, (140511/1000000)⟩, ⟨369, true, (141921/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [70, 11, 67], ⟨156, true, (58333/200000)⟩⟩, ⟨.polynomial 64, [12, 11, 65], ⟨578, true, (39601/125000)⟩⟩, ⟨.polynomial 40, [26], ⟨13, true, (155149/500000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (673489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [62, 79, 85, 37, 87, 82, 19], ⟨368, true, (24197/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [62, 50, 85, 10, 96, 30, 90], ⟨17, true, (25101/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [36, 77, 14, 19, 3, 31, 0], ⟨16, true, (54431/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [55, 18, 15, 83, 85, 81, 27], ⟨468, true, (129979/1000000)⟩⟩]
def state23 : List Endpoint := [⟨468, true, (129979/1000000)⟩, ⟨16, true, (54431/250000)⟩, ⟨17, true, (25101/200000)⟩, ⟨368, true, (24197/250000)⟩, ⟨134, false, (673489/1000000)⟩, ⟨13, true, (155149/500000)⟩, ⟨578, true, (39601/125000)⟩, ⟨156, true, (58333/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [62, 78, 80, 14, 57, 4], ⟨347, false, (502231/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [63, 79, 81, 15, 9, 78], ⟨178, true, (17997/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [62, 24, 20, 9, 33, 27, 93], ⟨236, true, (16209/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [63, 1, 9, 81, 63], ⟨178, false, (83081/200000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [59, 76, 22, 23, 89, 62, 28], ⟨136, true, (46467/200000)⟩⟩, ⟨.polynomial 43, [102, 6, 86], ⟨14, true, (100931/250000)⟩⟩, ⟨.polynomial 44, [101, 8, 84], ⟨15, true, (62301/200000)⟩⟩, ⟨.polynomial 46, [4, 96, 91], ⟨235, true, (34809/100000)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (34809/100000)⟩, ⟨15, true, (62301/200000)⟩, ⟨14, true, (100931/250000)⟩, ⟨136, true, (46467/200000)⟩, ⟨178, false, (83081/200000)⟩, ⟨236, true, (16209/100000)⟩, ⟨178, true, (17997/100000)⟩, ⟨347, false, (502231/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨235, true, (34809/100000)⟩, ⟨15, true, (62301/200000)⟩, ⟨14, true, (100931/250000)⟩, ⟨136, true, (46467/200000)⟩, ⟨178, false, (83081/200000)⟩, ⟨178, true, (17997/100000)⟩, ⟨347, false, (502231/1000000)⟩, ⟨468, true, (129979/1000000)⟩, ⟨368, true, (24197/250000)⟩, ⟨134, false, (673489/1000000)⟩, ⟨13, true, (155149/500000)⟩, ⟨578, true, (39601/125000)⟩, ⟨145, true, (326511/1000000)⟩, ⟨359, true, (199777/500000)⟩, ⟨357, true, (152687/500000)⟩, ⟨269, true, (339131/1000000)⟩, ⟨369, true, (141921/1000000)⟩, ⟨367, true, (106709/1000000)⟩, ⟨168, true, (88563/500000)⟩, ⟨358, true, (118821/1000000)⟩, ⟨246, true, (6327/62500)⟩, ⟨149, true, (309151/1000000)⟩, ⟨479, true, (123151/1000000)⟩, ⟨357, false, (140081/250000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 14, 17, 18, 19, 20, 23, 24, 30, 31, 49, 54, 61, 64, 65, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [45, 7, 18], ⟨148, true, (80021/200000)⟩⟩, ⟨.polynomial 51, [44, 8, 37], ⟨478, true, (315979/1000000)⟩⟩, ⟨.polynomial 52, [7, 39, 35], ⟨189, true, (36597/100000)⟩⟩, ⟨.polynomial 4, [67, 52, 13, 3, 35], ⟨123, true, (49723/250000)⟩⟩, ⟨.polynomial 5, [0, 23, 59, 53, 35], ⟨138, true, (23717/200000)⟩⟩, ⟨.polynomial 53, [56, 0, 55, 54, 14], ⟨358, true, (119149/1000000)⟩⟩, ⟨.polynomial 11, [50, 17, 4, 48, 10], ⟨457, true, (141667/1000000)⟩⟩, ⟨.polynomial 15, [41, 56, 4, 55, 45, 1, 34], ⟨168, true, (177283/1000000)⟩⟩]
def state25 : List Endpoint := [⟨168, true, (177283/1000000)⟩, ⟨457, true, (141667/1000000)⟩, ⟨358, true, (119149/1000000)⟩, ⟨138, true, (23717/200000)⟩, ⟨123, true, (49723/250000)⟩, ⟨189, true, (36597/100000)⟩, ⟨478, true, (315979/1000000)⟩, ⟨148, true, (80021/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 55, [20, 16, 7, 56, 54, 11, 33], ⟨346, true, (10957/100000)⟩⟩, ⟨.polynomial 17, [44, 63, 61, 54, 24, 53, 35], ⟨267, true, (6127/40000)⟩⟩, ⟨.polynomial 56, [58, 54, 27, 22, 24, 55, 19], ⟨567, true, (106743/1000000)⟩⟩, ⟨.polynomial 60, [59, 10, 19, 23, 5, 56, 20], ⟨568, true, (949/8000)⟩⟩, ⟨.polynomial 57, [60, 33, 28, 24, 25, 57, 21], ⟨569, true, (83333/500000)⟩⟩, ⟨.polynomial 20, [62, 49, 8, 2, 7, 52, 38], ⟨367, true, (106979/1000000)⟩⟩, ⟨.polynomial 22, [63, 48, 9, 1, 8, 52, 39], ⟨369, true, (71223/500000)⟩⟩, ⟨.polynomial 30, [35, 5, 58], ⟨247, true, (347407/1000000)⟩⟩]
def state26 : List Endpoint := [⟨247, true, (347407/1000000)⟩, ⟨369, true, (71223/500000)⟩, ⟨367, true, (106979/1000000)⟩, ⟨569, true, (83333/500000)⟩, ⟨568, true, (949/8000)⟩, ⟨567, true, (106743/1000000)⟩, ⟨267, true, (6127/40000)⟩, ⟨346, true, (10957/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [6, 68, 51], ⟨269, true, (13567/40000)⟩⟩, ⟨.polynomial 65, [8, 20, 62], ⟨134, true, (86981/200000)⟩⟩, ⟨.polynomial 33, [66, 4, 7], ⟨357, true, (153361/500000)⟩⟩, ⟨.polynomial 58, [67, 4, 6], ⟨359, true, (6283/15625)⟩⟩, ⟨.polynomial 34, [13, 64, 62], ⟨145, true, (327667/1000000)⟩⟩, ⟨.polynomial 35, [66, 28, 13], ⟨148, true, (200131/500000)⟩⟩, ⟨.polynomial 59, [64, 11, 61], ⟨156, true, (292743/1000000)⟩⟩, ⟨.polynomial 64, [12, 11, 59], ⟨578, true, (9949/31250)⟩⟩]
def state27 : List Endpoint := [⟨578, true, (9949/31250)⟩, ⟨156, true, (292743/1000000)⟩, ⟨148, true, (200131/500000)⟩, ⟨145, true, (327667/1000000)⟩, ⟨359, true, (6283/15625)⟩, ⟨357, true, (153361/500000)⟩, ⟨134, true, (86981/200000)⟩, ⟨269, true, (13567/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 40, [25], ⟨13, true, (62301/200000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (672333/1000000)⟩⟩, ⟨.polynomial 41, [8], ⟨145, false, (113019/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [57, 74, 80, 47, 82, 77, 21], ⟨368, true, (24209/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 50, 80, 12, 91, 30, 85], ⟨17, true, (31497/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [35, 72, 15, 20, 4, 31, 0], ⟨16, true, (439/2000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [53, 19, 16, 78, 80, 76, 28], ⟨468, true, (130009/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [4, 73, 75, 24, 55, 5], ⟨347, false, (125349/250000)⟩⟩]
def state28 : List Endpoint := [⟨347, false, (125349/250000)⟩, ⟨468, true, (130009/1000000)⟩, ⟨16, true, (439/2000)⟩, ⟨17, true, (31497/250000)⟩, ⟨368, true, (24209/250000)⟩, ⟨145, false, (113019/200000)⟩, ⟨134, false, (672333/1000000)⟩, ⟨13, true, (62301/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [5, 74, 76, 25, 83, 60], ⟨357, false, (280109/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [6, 75, 77, 26, 15, 82], ⟨137, true, (46447/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [7, 76, 78, 27, 80, 59], ⟨578, false, (53829/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [8, 77, 79, 28, 13, 76], ⟨178, true, (180087/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [61, 28, 24, 13, 36, 32, 91], ⟨236, true, (163023/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [62, 1, 13, 79, 62], ⟨178, false, (82769/200000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [3, 74, 26, 27, 87, 4, 33], ⟨136, true, (29101/125000)⟩⟩, ⟨.polynomial 43, [100, 9, 84], ⟨14, true, (811/2000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (811/2000)⟩, ⟨136, true, (29101/125000)⟩, ⟨178, false, (82769/200000)⟩, ⟨236, true, (163023/1000000)⟩, ⟨178, true, (180087/1000000)⟩, ⟨578, false, (53829/100000)⟩, ⟨137, true, (46447/250000)⟩, ⟨357, false, (280109/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨14, true, (811/2000)⟩, ⟨136, true, (29101/125000)⟩, ⟨178, false, (82769/200000)⟩, ⟨236, true, (163023/1000000)⟩, ⟨178, true, (180087/1000000)⟩, ⟨357, false, (280109/500000)⟩, ⟨347, false, (125349/250000)⟩, ⟨468, true, (130009/1000000)⟩, ⟨17, true, (31497/250000)⟩, ⟨368, true, (24209/250000)⟩, ⟨134, false, (672333/1000000)⟩, ⟨13, true, (62301/200000)⟩, ⟨578, true, (9949/31250)⟩, ⟨145, true, (327667/1000000)⟩, ⟨359, true, (6283/15625)⟩, ⟨357, true, (153361/500000)⟩, ⟨269, true, (13567/40000)⟩, ⟨369, true, (71223/500000)⟩, ⟨367, true, (106979/1000000)⟩, ⟨168, true, (177283/1000000)⟩, ⟨358, true, (119149/1000000)⟩, ⟨246, true, (6327/62500)⟩, ⟨149, true, (309151/1000000)⟩, ⟨479, true, (123151/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 23, 25, 26, 32, 34, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [59, 8, 42], ⟨15, true, (77997/250000)⟩⟩, ⟨.polynomial 46, [4, 54, 49], ⟨235, true, (349023/1000000)⟩⟩, ⟨.polynomial 49, [47, 9, 21], ⟨148, true, (100073/250000)⟩⟩, ⟨.polynomial 51, [46, 10, 39], ⟨478, true, (316009/1000000)⟩⟩, ⟨.polynomial 52, [8, 41, 37], ⟨189, true, (366087/1000000)⟩⟩, ⟨.polynomial 4, [69, 54, 16, 3, 37], ⟨123, true, (6241/31250)⟩⟩, ⟨.polynomial 5, [0, 26, 61, 55, 37], ⟨138, true, (29701/250000)⟩⟩, ⟨.polynomial 53, [58, 0, 57, 56, 17], ⟨358, true, (119397/1000000)⟩⟩]
def state30 : List Endpoint := [⟨358, true, (119397/1000000)⟩, ⟨138, true, (29701/250000)⟩, ⟨123, true, (6241/31250)⟩, ⟨189, true, (366087/1000000)⟩, ⟨478, true, (316009/1000000)⟩, ⟨148, true, (100073/250000)⟩, ⟨235, true, (349023/1000000)⟩, ⟨15, true, (77997/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 11, [52, 20, 4, 50, 10], ⟨457, true, (71279/500000)⟩⟩, ⟨.polynomial 15, [43, 58, 4, 57, 47, 1, 36], ⟨168, true, (177391/1000000)⟩⟩, ⟨.polynomial 55, [23, 19, 7, 58, 56, 11, 35], ⟨346, true, (109799/1000000)⟩⟩, ⟨.polynomial 17, [46, 65, 63, 56, 27, 55, 37], ⟨267, true, (76591/500000)⟩⟩, ⟨.polynomial 56, [60, 56, 30, 25, 27, 57, 22], ⟨567, true, (26857/250000)⟩⟩, ⟨.polynomial 60, [61, 10, 22, 26, 5, 58, 23], ⟨568, true, (119079/1000000)⟩⟩, ⟨.polynomial 57, [62, 36, 31, 27, 28, 59, 24], ⟨569, true, (167807/1000000)⟩⟩, ⟨.polynomial 20, [64, 51, 8, 2, 7, 54, 40], ⟨367, true, (53567/500000)⟩⟩]
def state31 : List Endpoint := [⟨367, true, (53567/500000)⟩, ⟨569, true, (167807/1000000)⟩, ⟨568, true, (119079/1000000)⟩, ⟨567, true, (26857/250000)⟩, ⟨267, true, (76591/500000)⟩, ⟨346, true, (109799/1000000)⟩, ⟨168, true, (177391/1000000)⟩, ⟨457, true, (71279/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [65, 50, 9, 1, 8, 54, 41], ⟨369, true, (71369/500000)⟩⟩, ⟨.polynomial 30, [38, 5, 60], ⟨247, true, (173707/500000)⟩⟩, ⟨.polynomial 31, [6, 70, 53], ⟨269, true, (169591/500000)⟩⟩, ⟨.polynomial 65, [8, 20, 64], ⟨134, true, (435607/1000000)⟩⟩, ⟨.polynomial 33, [68, 4, 7], ⟨357, true, (153781/500000)⟩⟩, ⟨.polynomial 58, [69, 4, 6], ⟨359, true, (80709/200000)⟩⟩, ⟨.polynomial 34, [13, 66, 64], ⟨145, true, (164279/500000)⟩⟩, ⟨.polynomial 35, [68, 30, 13], ⟨148, true, (1001/2500)⟩⟩]
def state32 : List Endpoint := [⟨148, true, (1001/2500)⟩, ⟨145, true, (164279/500000)⟩, ⟨359, true, (80709/200000)⟩, ⟨357, true, (153781/500000)⟩, ⟨134, true, (435607/1000000)⟩, ⟨269, true, (169591/500000)⟩, ⟨247, true, (173707/500000)⟩, ⟨369, true, (71369/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 59, [66, 11, 63], ⟨156, true, (73357/250000)⟩⟩, ⟨.polynomial 64, [12, 11, 61], ⟨578, true, (319507/1000000)⟩⟩, ⟨.polynomial 40, [25], ⟨13, true, (77997/250000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (335721/500000)⟩⟩, ⟨.polynomial 41, [8], ⟨145, false, (564393/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [59, 76, 82, 50, 84, 79, 21], ⟨368, true, (12109/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [59, 53, 82, 12, 93, 30, 87], ⟨17, true, (126177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [37, 74, 15, 20, 4, 31, 0], ⟨16, true, (55081/250000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (55081/250000)⟩, ⟨17, true, (126177/1000000)⟩, ⟨368, true, (12109/125000)⟩, ⟨145, false, (564393/1000000)⟩, ⟨134, false, (335721/500000)⟩, ⟨13, true, (77997/250000)⟩, ⟨578, true, (319507/1000000)⟩, ⟨156, true, (73357/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [37, 19, 16, 80, 82, 78, 28], ⟨468, true, (130021/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [4, 75, 77, 24, 57, 5], ⟨347, false, (250293/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [5, 76, 78, 25, 85, 62], ⟨357, false, (111967/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [6, 77, 79, 26, 15, 84], ⟨137, true, (37227/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [7, 78, 80, 27, 82, 61], ⟨578, false, (537933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [8, 79, 81, 28, 13, 78], ⟨178, true, (180333/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [63, 28, 24, 13, 36, 32, 93], ⟨236, true, (81717/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [64, 1, 13, 81, 64], ⟨178, false, (206353/500000)⟩⟩]
def state34 : List Endpoint := [⟨178, false, (206353/500000)⟩, ⟨236, true, (81717/500000)⟩, ⟨178, true, (180333/1000000)⟩, ⟨578, false, (537933/1000000)⟩, ⟨137, true, (37227/200000)⟩, ⟨357, false, (111967/200000)⟩, ⟨347, false, (250293/500000)⟩, ⟨468, true, (130021/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨178, false, (206353/500000)⟩, ⟨236, true, (81717/500000)⟩, ⟨178, true, (180333/1000000)⟩, ⟨578, false, (537933/1000000)⟩, ⟨137, true, (37227/200000)⟩, ⟨357, false, (111967/200000)⟩, ⟨347, false, (250293/500000)⟩, ⟨468, true, (130021/1000000)⟩, ⟨16, true, (55081/250000)⟩, ⟨17, true, (126177/1000000)⟩, ⟨368, true, (12109/125000)⟩, ⟨134, false, (335721/500000)⟩, ⟨13, true, (77997/250000)⟩, ⟨578, true, (319507/1000000)⟩, ⟨145, true, (164279/500000)⟩, ⟨359, true, (80709/200000)⟩, ⟨357, true, (153781/500000)⟩, ⟨269, true, (169591/500000)⟩, ⟨369, true, (71369/500000)⟩, ⟨367, true, (53567/500000)⟩, ⟨568, true, (119079/1000000)⟩, ⟨567, true, (26857/250000)⟩, ⟨168, true, (177391/1000000)⟩, ⟨358, true, (119397/1000000)⟩, ⟨138, true, (29701/250000)⟩, ⟨246, true, (6327/62500)⟩, ⟨149, true, (309151/1000000)⟩, ⟨479, true, (123151/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 21, 23, 24, 26, 27, 30, 32, 33, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [3, 40, 20, 21, 53, 4, 24], ⟨136, true, (4663/20000)⟩⟩, ⟨.polynomial 43, [66, 9, 50], ⟨14, true, (101581/250000)⟩⟩, ⟨.polynomial 44, [65, 11, 48], ⟨15, true, (312177/1000000)⟩⟩, ⟨.polynomial 46, [4, 60, 55], ⟨235, true, (174717/500000)⟩⟩, ⟨.polynomial 49, [53, 11, 26], ⟨148, true, (100103/250000)⟩⟩, ⟨.polynomial 51, [52, 12, 45], ⟨478, true, (316021/1000000)⟩⟩, ⟨.polynomial 52, [8, 47, 43], ⟨189, true, (366333/1000000)⟩⟩, ⟨.polynomial 4, [75, 60, 19, 3, 43], ⟨123, true, (100027/500000)⟩⟩]
def state35 : List Endpoint := [⟨123, true, (100027/500000)⟩, ⟨189, true, (366333/1000000)⟩, ⟨478, true, (316021/1000000)⟩, ⟨148, true, (100103/250000)⟩, ⟨235, true, (174717/500000)⟩, ⟨15, true, (312177/1000000)⟩, ⟨14, true, (101581/250000)⟩, ⟨136, true, (4663/20000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 5, [0, 31, 67, 61, 43], ⟨138, true, (59463/500000)⟩⟩, ⟨.polynomial 53, [64, 0, 63, 62, 20], ⟨358, true, (5979/50000)⟩⟩, ⟨.polynomial 11, [58, 23, 4, 56, 10], ⟨457, true, (143211/1000000)⟩⟩, ⟨.polynomial 15, [49, 64, 4, 63, 53, 1, 42], ⟨168, true, (177491/1000000)⟩⟩, ⟨.polynomial 55, [26, 22, 7, 64, 62, 11, 41], ⟨346, true, (10997/100000)⟩⟩, ⟨.polynomial 17, [52, 71, 69, 62, 30, 61, 43], ⟨267, true, (153183/1000000)⟩⟩, ⟨.polynomial 56, [66, 62, 33, 28, 30, 63, 25], ⟨567, true, (21581/200000)⟩⟩, ⟨.polynomial 60, [67, 10, 25, 29, 5, 64, 26], ⟨568, true, (4777/40000)⟩⟩]
def state36 : List Endpoint := [⟨568, true, (4777/40000)⟩, ⟨567, true, (21581/200000)⟩, ⟨267, true, (153183/1000000)⟩, ⟨346, true, (10997/100000)⟩, ⟨168, true, (177491/1000000)⟩, ⟨457, true, (143211/1000000)⟩, ⟨358, true, (5979/50000)⟩, ⟨138, true, (59463/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 57, [68, 42, 34, 30, 31, 65, 27], ⟨569, true, (2107/12500)⟩⟩, ⟨.polynomial 20, [70, 57, 8, 2, 7, 60, 46], ⟨367, true, (107239/1000000)⟩⟩, ⟨.polynomial 22, [71, 56, 9, 1, 8, 60, 47], ⟨369, true, (71467/500000)⟩⟩, ⟨.polynomial 30, [44, 5, 66], ⟨247, true, (69483/200000)⟩⟩, ⟨.polynomial 31, [6, 76, 59], ⟨269, true, (339183/1000000)⟩⟩, ⟨.polynomial 65, [8, 20, 70], ⟨134, true, (10903/25000)⟩⟩, ⟨.polynomial 33, [74, 4, 7], ⟨357, true, (19259/62500)⟩⟩, ⟨.polynomial 58, [75, 4, 6], ⟨359, true, (202247/500000)⟩⟩]
def state37 : List Endpoint := [⟨359, true, (202247/500000)⟩, ⟨357, true, (19259/62500)⟩, ⟨134, true, (10903/25000)⟩, ⟨269, true, (339183/1000000)⟩, ⟨247, true, (69483/200000)⟩, ⟨369, true, (71467/500000)⟩, ⟨367, true, (107239/1000000)⟩, ⟨569, true, (2107/12500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 34, [13, 72, 70], ⟨145, true, (329211/1000000)⟩⟩, ⟨.polynomial 35, [74, 32, 13], ⟨148, true, (6258/15625)⟩⟩, ⟨.polynomial 59, [72, 11, 69], ⟨156, true, (58781/200000)⟩⟩, ⟨.polynomial 64, [12, 11, 67], ⟨578, true, (32033/100000)⟩⟩, ⟨.polynomial 40, [25], ⟨13, true, (312177/1000000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (670789/1000000)⟩⟩, ⟨.polynomial 41, [8], ⟨145, false, (14097/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [65, 82, 88, 56, 90, 85, 21], ⟨368, true, (96899/1000000)⟩⟩]
def state38 : List Endpoint := [⟨368, true, (96899/1000000)⟩, ⟨145, false, (14097/25000)⟩, ⟨134, false, (670789/1000000)⟩, ⟨13, true, (312177/1000000)⟩, ⟨578, true, (32033/100000)⟩, ⟨156, true, (58781/200000)⟩, ⟨148, true, (6258/15625)⟩, ⟨145, true, (329211/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [65, 59, 88, 12, 99, 30, 93], ⟨17, true, (15783/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [39, 80, 15, 20, 4, 31, 0], ⟨16, true, (220799/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [39, 19, 16, 86, 88, 84, 28], ⟨468, true, (2032/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [4, 81, 83, 24, 63, 5], ⟨347, false, (499993/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [5, 82, 84, 25, 91, 68], ⟨357, false, (111911/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [6, 83, 85, 26, 15, 90], ⟨137, true, (186389/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [7, 84, 86, 27, 88, 67], ⟨578, false, (67209/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [8, 85, 87, 28, 13, 84], ⟨178, true, (45129/250000)⟩⟩]
def state39 : List Endpoint := [⟨178, true, (45129/250000)⟩, ⟨578, false, (67209/125000)⟩, ⟨137, true, (186389/1000000)⟩, ⟨357, false, (111911/200000)⟩, ⟨347, false, (499993/1000000)⟩, ⟨468, true, (2032/15625)⟩, ⟨16, true, (220799/1000000)⟩, ⟨17, true, (15783/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨178, true, (45129/250000)⟩, ⟨578, false, (67209/125000)⟩, ⟨137, true, (186389/1000000)⟩, ⟨357, false, (111911/200000)⟩, ⟨347, false, (499993/1000000)⟩, ⟨468, true, (2032/15625)⟩, ⟨16, true, (220799/1000000)⟩, ⟨17, true, (15783/125000)⟩, ⟨368, true, (96899/1000000)⟩, ⟨134, false, (670789/1000000)⟩, ⟨13, true, (312177/1000000)⟩, ⟨578, true, (32033/100000)⟩, ⟨156, true, (58781/200000)⟩, ⟨145, true, (329211/1000000)⟩, ⟨359, true, (202247/500000)⟩, ⟨357, true, (19259/62500)⟩, ⟨269, true, (339183/1000000)⟩, ⟨369, true, (71467/500000)⟩, ⟨367, true, (107239/1000000)⟩, ⟨568, true, (4777/40000)⟩, ⟨567, true, (21581/200000)⟩, ⟨168, true, (177491/1000000)⟩, ⟨358, true, (5979/50000)⟩, ⟨138, true, (59463/500000)⟩, ⟨123, true, (100027/500000)⟩, ⟨235, true, (174717/500000)⟩, ⟨246, true, (6327/62500)⟩, ⟨149, true, (309151/1000000)⟩, ⟨479, true, (123151/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 24, 25, 28, 30, 31, 32, 36, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [30, 21, 19, 12, 25, 24, 60], ⟨236, true, (2557/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [31, 1, 12, 48, 31], ⟨178, false, (411883/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [3, 43, 21, 22, 56, 4, 25], ⟨136, true, (233379/1000000)⟩⟩, ⟨.polynomial 43, [69, 9, 53], ⟨14, true, (406799/1000000)⟩⟩, ⟨.polynomial 44, [68, 11, 51], ⟨15, true, (39033/125000)⟩⟩, ⟨.polynomial 46, [4, 63, 58], ⟨235, true, (21853/62500)⟩⟩, ⟨.polynomial 49, [56, 11, 27], ⟨148, true, (400539/1000000)⟩⟩, ⟨.polynomial 51, [55, 12, 48], ⟨478, true, (19753/62500)⟩⟩]
def state40 : List Endpoint := [⟨478, true, (19753/62500)⟩, ⟨148, true, (400539/1000000)⟩, ⟨235, true, (21853/62500)⟩, ⟨15, true, (39033/125000)⟩, ⟨14, true, (406799/1000000)⟩, ⟨136, true, (233379/1000000)⟩, ⟨178, false, (411883/1000000)⟩, ⟨236, true, (2557/15625)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 52, [8, 50, 46], ⟨189, true, (91629/250000)⟩⟩, ⟨.polynomial 4, [78, 63, 19, 3, 46], ⟨123, true, (200207/1000000)⟩⟩, ⟨.polynomial 5, [0, 32, 70, 64, 46], ⟨138, true, (119/1000)⟩⟩, ⟨.polynomial 53, [67, 0, 66, 65, 20], ⟨358, true, (119711/1000000)⟩⟩, ⟨.polynomial 11, [61, 23, 4, 59, 10], ⟨457, true, (143689/1000000)⟩⟩, ⟨.polynomial 15, [52, 67, 4, 66, 56, 1, 45], ⟨168, true, (177563/1000000)⟩⟩, ⟨.polynomial 55, [27, 22, 7, 67, 65, 11, 44], ⟨346, true, (55049/500000)⟩⟩, ⟨.polynomial 17, [55, 74, 72, 65, 31, 64, 46], ⟨267, true, (4787/31250)⟩⟩]
def state41 : List Endpoint := [⟨267, true, (4787/31250)⟩, ⟨346, true, (55049/500000)⟩, ⟨168, true, (177563/1000000)⟩, ⟨457, true, (143689/1000000)⟩, ⟨358, true, (119711/1000000)⟩, ⟨138, true, (119/1000)⟩, ⟨123, true, (200207/1000000)⟩, ⟨189, true, (91629/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 56, [69, 65, 34, 29, 31, 66, 25], ⟨567, true, (54123/500000)⟩⟩, ⟨.polynomial 60, [70, 10, 25, 30, 5, 67, 26], ⟨568, true, (23937/200000)⟩⟩, ⟨.polynomial 57, [71, 45, 35, 31, 32, 68, 27], ⟨569, true, (169091/1000000)⟩⟩, ⟨.polynomial 20, [73, 60, 8, 2, 7, 63, 49], ⟨367, true, (107313/1000000)⟩⟩, ⟨.polynomial 22, [74, 59, 9, 1, 8, 63, 50], ⟨369, true, (14307/100000)⟩⟩, ⟨.polynomial 30, [47, 5, 69], ⟨247, true, (43427/125000)⟩⟩, ⟨.polynomial 31, [6, 79, 62], ⟨269, true, (21199/62500)⟩⟩, ⟨.polynomial 65, [8, 20, 73], ⟨134, true, (436477/1000000)⟩⟩]
def state42 : List Endpoint := [⟨134, true, (436477/1000000)⟩, ⟨269, true, (21199/62500)⟩, ⟨247, true, (43427/125000)⟩, ⟨369, true, (14307/100000)⟩, ⟨367, true, (107313/1000000)⟩, ⟨569, true, (169091/1000000)⟩, ⟨568, true, (23937/200000)⟩, ⟨567, true, (54123/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 33, [77, 4, 7], ⟨357, true, (308559/1000000)⟩⟩, ⟨.polynomial 58, [78, 4, 6], ⟨359, true, (405161/1000000)⟩⟩, ⟨.polynomial 34, [13, 75, 73], ⟨145, true, (329689/1000000)⟩⟩, ⟨.polynomial 35, [77, 32, 13], ⟨148, true, (400611/1000000)⟩⟩, ⟨.polynomial 59, [75, 11, 72], ⟨156, true, (147123/500000)⟩⟩, ⟨.polynomial 64, [12, 11, 70], ⟨578, true, (320931/1000000)⟩⟩, ⟨.polynomial 40, [25], ⟨13, true, (39033/125000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (670311/1000000)⟩⟩]
def state43 : List Endpoint := [⟨134, false, (670311/1000000)⟩, ⟨13, true, (39033/125000)⟩, ⟨578, true, (320931/1000000)⟩, ⟨156, true, (147123/500000)⟩, ⟨148, true, (400611/1000000)⟩, ⟨145, true, (329689/1000000)⟩, ⟨359, true, (405161/1000000)⟩, ⟨357, true, (308559/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨134, false, (670311/1000000)⟩, ⟨13, true, (39033/125000)⟩, ⟨578, true, (320931/1000000)⟩, ⟨156, true, (147123/500000)⟩, ⟨148, true, (400611/1000000)⟩, ⟨145, true, (329689/1000000)⟩, ⟨359, true, (405161/1000000)⟩, ⟨357, true, (308559/1000000)⟩, ⟨134, true, (436477/1000000)⟩, ⟨269, true, (21199/62500)⟩, ⟨247, true, (43427/125000)⟩, ⟨369, true, (14307/100000)⟩, ⟨367, true, (107313/1000000)⟩, ⟨568, true, (23937/200000)⟩, ⟨567, true, (54123/500000)⟩, ⟨346, true, (55049/500000)⟩, ⟨168, true, (177563/1000000)⟩, ⟨457, true, (143689/1000000)⟩, ⟨358, true, (119711/1000000)⟩, ⟨138, true, (119/1000)⟩, ⟨123, true, (200207/1000000)⟩, ⟨478, true, (19753/62500)⟩, ⟨235, true, (21853/62500)⟩, ⟨14, true, (406799/1000000)⟩, ⟨357, false, (111911/200000)⟩, ⟨347, false, (499993/1000000)⟩, ⟨246, true, (6327/62500)⟩, ⟨149, true, (309151/1000000)⟩, ⟨479, true, (123151/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨135, false, (867571/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 28, 35, 36, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 41, [8], ⟨145, false, (563523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [35, 52, 58, 27, 59, 55, 19], ⟨368, true, (48459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [35, 30, 58, 12, 68, 25, 62], ⟨17, true, (63157/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [28, 50, 15, 18, 4, 26, 0], ⟨16, true, (221101/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [28, 18, 16, 56, 58, 54, 25], ⟨468, true, (130071/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [4, 51, 53, 22, 34, 5], ⟨347, false, (99913/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [5, 52, 54, 23, 61, 38], ⟨357, false, (1748/3125)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [6, 53, 55, 24, 15, 60], ⟨137, true, (93283/500000)⟩⟩]
def state44 : List Endpoint := [⟨137, true, (93283/500000)⟩, ⟨357, false, (1748/3125)⟩, ⟨347, false, (99913/200000)⟩, ⟨468, true, (130071/1000000)⟩, ⟨16, true, (221101/1000000)⟩, ⟨17, true, (63157/500000)⟩, ⟨368, true, (48459/500000)⟩, ⟨145, false, (563523/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [7, 54, 56, 25, 58, 38], ⟨578, false, (53749/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [8, 55, 57, 26, 13, 54], ⟨178, true, (180647/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [40, 26, 23, 13, 32, 30, 68], ⟨236, true, (40943/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [41, 1, 13, 57, 41], ⟨178, false, (205641/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [3, 52, 25, 26, 65, 4, 31], ⟨136, true, (46707/200000)⟩⟩, ⟨.polynomial 43, [77, 9, 62], ⟨14, true, (407101/1000000)⟩⟩, ⟨.polynomial 44, [76, 11, 60], ⟨15, true, (156157/500000)⟩⟩, ⟨.polynomial 46, [4, 72, 67], ⟨235, true, (87443/250000)⟩⟩]
def state45 : List Endpoint := [⟨235, true, (87443/250000)⟩, ⟨15, true, (156157/500000)⟩, ⟨14, true, (407101/1000000)⟩, ⟨136, true, (46707/200000)⟩, ⟨178, false, (205641/500000)⟩, ⟨236, true, (40943/250000)⟩, ⟨178, true, (180647/1000000)⟩, ⟨578, false, (53749/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 49, [65, 11, 32], ⟨148, true, (200317/500000)⟩⟩, ⟨.polynomial 51, [64, 12, 57], ⟨478, true, (316071/1000000)⟩⟩, ⟨.polynomial 52, [8, 59, 55], ⟨189, true, (366647/1000000)⟩⟩, ⟨.polynomial 4, [86, 72, 20, 3, 55], ⟨123, true, (200287/1000000)⟩⟩, ⟨.polynomial 5, [0, 38, 78, 73, 55], ⟨138, true, (14881/125000)⟩⟩, ⟨.polynomial 53, [76, 0, 75, 74, 21], ⟨358, true, (59903/500000)⟩⟩, ⟨.polynomial 11, [70, 24, 4, 68, 10], ⟨457, true, (3601/25000)⟩⟩, ⟨.polynomial 15, [61, 76, 4, 75, 65, 1, 54], ⟨168, true, (35523/200000)⟩⟩]
def state46 : List Endpoint := [⟨168, true, (35523/200000)⟩, ⟨457, true, (3601/25000)⟩, ⟨358, true, (59903/500000)⟩, ⟨138, true, (14881/125000)⟩, ⟨123, true, (200287/1000000)⟩, ⟨189, true, (366647/1000000)⟩, ⟨478, true, (316071/1000000)⟩, ⟨148, true, (200317/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 55, [29, 22, 7, 76, 74, 11, 54], ⟨346, true, (11019/100000)⟩⟩, ⟨.polynomial 56, [77, 73, 37, 30, 32, 74, 25], ⟨567, true, (54247/500000)⟩⟩, ⟨.polynomial 60, [78, 9, 24, 31, 4, 75, 26], ⟨568, true, (959/8000)⟩⟩, ⟨.polynomial 57, [79, 54, 38, 32, 33, 76, 27], ⟨569, true, (169473/1000000)⟩⟩, ⟨.polynomial 20, [81, 68, 7, 2, 6, 71, 58], ⟨367, true, (53683/500000)⟩⟩, ⟨.polynomial 22, [82, 67, 8, 1, 7, 71, 59], ⟨369, true, (143167/1000000)⟩⟩, ⟨.polynomial 65, [5, 17, 79], ⟨134, true, (17469/40000)⟩⟩, ⟨.polynomial 33, [83, 2, 5], ⟨357, true, (15443/50000)⟩⟩]
def state47 : List Endpoint := [⟨357, true, (15443/50000)⟩, ⟨134, true, (17469/40000)⟩, ⟨369, true, (143167/1000000)⟩, ⟨367, true, (53683/500000)⟩, ⟨569, true, (169473/1000000)⟩, ⟨568, true, (959/8000)⟩, ⟨567, true, (54247/500000)⟩, ⟨346, true, (11019/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨357, true, (15443/50000)⟩, ⟨134, true, (17469/40000)⟩, ⟨369, true, (143167/1000000)⟩, ⟨367, true, (53683/500000)⟩, ⟨569, true, (169473/1000000)⟩, ⟨568, true, (959/8000)⟩, ⟨567, true, (54247/500000)⟩, ⟨346, true, (11019/100000)⟩, ⟨168, true, (35523/200000)⟩, ⟨457, true, (3601/25000)⟩, ⟨358, true, (59903/500000)⟩, ⟨123, true, (200287/1000000)⟩, ⟨478, true, (316071/1000000)⟩, ⟨235, true, (87443/250000)⟩, ⟨15, true, (156157/500000)⟩, ⟨14, true, (407101/1000000)⟩, ⟨357, false, (1748/3125)⟩, ⟨347, false, (99913/200000)⟩, ⟨468, true, (130071/1000000)⟩, ⟨269, true, (21199/62500)⟩, ⟨247, true, (43427/125000)⟩, ⟨246, true, (6327/62500)⟩, ⟨149, true, (309151/1000000)⟩, ⟨479, true, (123151/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (11618/15625)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132429/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 25, 26, 27, 41, 42, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 58, [45, 2, 4], ⟨359, true, (10141/25000)⟩⟩, ⟨.polynomial 34, [10, 42, 40], ⟨145, true, (8251/25000)⟩⟩, ⟨.polynomial 35, [44, 20, 10], ⟨148, true, (200343/500000)⟩⟩, ⟨.polynomial 59, [42, 9, 39], ⟨156, true, (147247/500000)⟩⟩, ⟨.polynomial 64, [10, 9, 37], ⟨578, true, (321369/1000000)⟩⟩, ⟨.polynomial 40, [19], ⟨13, true, (156157/500000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (16749/25000)⟩⟩, ⟨.polynomial 41, [8], ⟨145, false, (22531/40000)⟩⟩]
def state48 : List Endpoint := [⟨145, false, (22531/40000)⟩, ⟨134, false, (16749/25000)⟩, ⟨13, true, (156157/500000)⟩, ⟨578, true, (321369/1000000)⟩, ⟨156, true, (147247/500000)⟩, ⟨148, true, (200343/500000)⟩, ⟨145, true, (8251/25000)⟩, ⟨359, true, (10141/25000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [35, 52, 58, 29, 59, 55, 18], ⟨368, true, (24233/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [35, 32, 58, 29, 67, 24, 62], ⟨17, true, (126347/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [27, 50, 13, 17, 4, 25, 0], ⟨16, true, (110653/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [27, 17, 14, 56, 58, 54, 23], ⟨468, true, (16261/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [4, 51, 53, 21, 9, 50], ⟨178, true, (180739/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [37, 21, 18, 9, 26, 24, 64], ⟨236, true, (163851/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [38, 1, 9, 53, 38], ⟨178, false, (102711/250000)⟩⟩, ⟨.polynomial 43, [71, 4, 57], ⟨14, true, (203653/500000)⟩⟩]
def state49 : List Endpoint := [⟨14, true, (203653/500000)⟩, ⟨178, false, (102711/250000)⟩, ⟨236, true, (163851/1000000)⟩, ⟨178, true, (180739/1000000)⟩, ⟨468, true, (16261/125000)⟩, ⟨16, true, (110653/500000)⟩, ⟨17, true, (126347/1000000)⟩, ⟨368, true, (24233/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 46, [2, 66, 61], ⟨235, true, (349851/1000000)⟩⟩, ⟨.polynomial 49, [59, 5, 25], ⟨148, true, (400703/1000000)⟩⟩, ⟨.polynomial 51, [58, 6, 51], ⟨478, true, (39511/125000)⟩⟩, ⟨.polynomial 52, [6, 53, 49], ⟨189, true, (366739/1000000)⟩⟩, ⟨.polynomial 4, [79, 66, 14, 3, 49], ⟨123, true, (40067/200000)⟩⟩, ⟨.polynomial 5, [0, 31, 72, 67, 49], ⟨138, true, (119081/1000000)⟩⟩, ⟨.polynomial 53, [70, 0, 69, 68, 15], ⟨358, true, (959/8000)⟩⟩, ⟨.polynomial 11, [64, 18, 4, 62, 8], ⟨457, true, (18037/125000)⟩⟩]
def state50 : List Endpoint := [⟨457, true, (18037/125000)⟩, ⟨358, true, (959/8000)⟩, ⟨138, true, (119081/1000000)⟩, ⟨123, true, (40067/200000)⟩, ⟨189, true, (366739/1000000)⟩, ⟨478, true, (39511/125000)⟩, ⟨148, true, (400703/1000000)⟩, ⟨235, true, (349851/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨457, true, (18037/125000)⟩, ⟨358, true, (959/8000)⟩, ⟨138, true, (119081/1000000)⟩, ⟨189, true, (366739/1000000)⟩, ⟨478, true, (39511/125000)⟩, ⟨148, true, (400703/1000000)⟩, ⟨235, true, (349851/1000000)⟩, ⟨14, true, (203653/500000)⟩, ⟨368, true, (24233/250000)⟩, ⟨134, false, (16749/25000)⟩, ⟨13, true, (156157/500000)⟩, ⟨145, true, (8251/25000)⟩, ⟨359, true, (10141/25000)⟩, ⟨357, true, (15443/50000)⟩, ⟨369, true, (143167/1000000)⟩, ⟨367, true, (53683/500000)⟩, ⟨269, true, (21199/62500)⟩, ⟨247, true, (43427/125000)⟩, ⟨149, true, (309151/1000000)⟩, ⟨479, true, (123151/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨359, false, (11618/15625)⟩, ⟨249, false, (875981/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 4, 5, 6, 7, 8, 15, 17, 18, 22, 23, 24, 26, 27, 43, 44, 46, 47, 48, 49, 50, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 15, [23, 35, 3, 34, 26, 1, 21], ⟨168, true, (44413/250000)⟩⟩, ⟨.polynomial 56, [35, 33, 16, 12, 14, 34, 10], ⟨567, true, (4347/40000)⟩⟩, ⟨.polynomial 60, [36, 7, 10, 13, 3, 35, 11], ⟨568, true, (60007/500000)⟩⟩, ⟨.polynomial 57, [37, 21, 17, 14, 15, 36, 12], ⟨569, true, (169751/1000000)⟩⟩, ⟨.polynomial 61, [48, 31, 11, 19, 14, 35, 13], ⟨67, true, (37017/250000)⟩⟩, ⟨.polynomial 20, [40, 30, 7, 3, 6, 32, 25], ⟨367, true, (26851/250000)⟩⟩, ⟨.polynomial 22, [41, 29, 8, 2, 7, 32, 26], ⟨369, true, (143237/1000000)⟩⟩, ⟨.polynomial 28, [2, 46, 31], ⟨69, true, (83517/250000)⟩⟩]
def state51 : List Endpoint := [⟨69, true, (83517/250000)⟩, ⟨369, true, (143237/1000000)⟩, ⟨367, true, (26851/250000)⟩, ⟨67, true, (37017/250000)⟩, ⟨569, true, (169751/1000000)⟩, ⟨568, true, (60007/500000)⟩, ⟨567, true, (4347/40000)⟩, ⟨168, true, (44413/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 33, [42, 2, 6], ⟨357, true, (309079/1000000)⟩⟩, ⟨.polynomial 58, [43, 2, 5], ⟨359, true, (101497/250000)⟩⟩, ⟨.polynomial 34, [10, 42, 40], ⟨145, true, (41287/125000)⟩⟩, ⟨.polynomial 59, [41, 9, 38], ⟨156, true, (11787/40000)⟩⟩, ⟨.polynomial 38, [9, 8, 35], ⟨589, true, (76553/200000)⟩⟩, ⟨.polynomial 41, [2], ⟨134, false, (83713/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [36, 33, 51, 31, 59, 21, 54], ⟨17, true, (3949/31250)⟩⟩]
def state52 : List Endpoint := [⟨17, true, (3949/31250)⟩, ⟨134, false, (83713/125000)⟩, ⟨589, true, (76553/200000)⟩, ⟨156, true, (11787/40000)⟩, ⟨145, true, (41287/125000)⟩, ⟨359, true, (101497/250000)⟩, ⟨357, true, (309079/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-203653/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-349851/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((83713/125000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-101497/250000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor8 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-76553/200000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((83713/125000),[])]
def factor11 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-11787/40000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-39511/125000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-3949/31250),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-83517/250000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-309079/1000000),[])]
def factor22 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-21199/62500),[])]
def factor23 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (4,5,1,6) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((551/1000),[]), (-1,[7]), (-1,[5, 6]), (1,[3, 6])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (4,9,1,6) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[3, 6]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-449/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-44413/250000),[])]
def factor39 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (203653/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((203653/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨235, true, (349851/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((349851/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (83713/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((83713/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (101497/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((101497/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (76553/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((76553/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (41287/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((41287/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (11787/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((11787/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (39511/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((39511/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (3949/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((3949/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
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
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (83517/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((83517/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (309079/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((309079/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (21199/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((21199/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,1,6) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,9,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (44413/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((44413/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((25407/200000),(289059/1000000)), ((124671/1000000),(126733/250000)), ((560593/1000000),(171331/200000)), ((424983/1000000),(775813/1000000)), ((560593/1000000),(171331/200000)), ((534331/1000000),(872949/1000000)), ((92771/200000),(190943/250000)), ((358201/1000000),(321971/500000)), ((217671/1000000),(33699/62500)), ((113673/200000),(844367/1000000)), ((751843/1000000),1), ((127029/1000000),(267833/1000000)), ((124671/1000000),(44159/100000)), ((858163/1000000),1)]

def box0 : Box := [((31267/250000),(723/2500)), ((124019/1000000),(12943/25000)), ((53091/100000),(867571/1000000)), ((212333/500000),(197761/250000)), ((270769/500000),(867571/1000000)), ((266187/500000),(437467/500000)), ((79313/200000),(220/251)), ((336863/1000000),(47691/62500)), ((83003/500000),(622099/1000000)), ((546327/1000000),(218733/250000)), ((89279/125000),1), ((31267/250000),(409307/1000000)), ((124019/1000000),(461583/1000000)), ((856223/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(109199/200000)⟩, ⟨1,5,true,(266187/500000)⟩, ⟨2,12,false,(54869/100000)⟩, ⟨3,1,false,(12943/25000)⟩, ⟨4,10,true,(89279/125000)⟩, ⟨5,3,false,(197761/250000)⟩, ⟨6,12,false,(461583/1000000)⟩, ⟨7,4,true,(270769/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31267/250000),(723/2500)), ((124019/1000000),(12943/25000)), ((53091/100000),(867571/1000000)), ((212333/500000),(779467/1000000)), ((555783/1000000),(867571/1000000)), ((266187/500000),(437467/500000)), ((79313/200000),(220/251)), ((336863/1000000),(739643/1000000)), ((4213/25000),(558669/1000000)), ((546327/1000000),(424137/500000)), ((89279/125000),1), ((31267/250000),(135723/500000)), ((124019/1000000),(225927/500000)), ((856223/1000000),1)]
def cutGroup1 : List Cut := [⟨8,12,false,(225927/500000)⟩, ⟨9,4,true,(555783/1000000)⟩, ⟨9,11,false,(135723/500000)⟩, ⟨10,3,false,(779467/1000000)⟩, ⟨11,7,false,(739643/1000000)⟩, ⟨12,8,false,(558669/1000000)⟩, ⟨13,8,true,(4213/25000)⟩, ⟨14,9,false,(424137/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31267/250000),(723/2500)), ((124019/1000000),(12943/25000)), ((53091/100000),(867571/1000000)), ((212333/500000),(779467/1000000)), ((555783/1000000),(867571/1000000)), ((266187/500000),(437467/500000)), ((463203/1000000),(774571/1000000)), ((168439/500000),(739643/1000000)), ((217019/1000000),(139623/250000)), ((1413/2500),(424137/500000)), ((89279/125000),1), ((31267/250000),(135723/500000)), ((124019/1000000),(225927/500000)), ((856223/1000000),1)]
def cutGroup2 : List Cut := [⟨15,9,true,(1413/2500)⟩, ⟨16,7,true,(168439/500000)⟩, ⟨17,8,true,(168681/1000000)⟩, ⟨18,8,true,(217019/1000000)⟩, ⟨19,6,false,(774571/1000000)⟩, ⟨20,6,true,(82369/200000)⟩, ⟨21,8,false,(139623/250000)⟩, ⟨22,6,true,(463203/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31267/250000),(723/2500)), ((124297/1000000),(12943/25000)), ((555783/1000000),(171577/200000)), ((424801/1000000),(779467/1000000)), ((555783/1000000),(171577/200000)), ((266187/500000),(436637/500000)), ((463203/1000000),(774571/1000000)), ((168439/500000),(368857/500000)), ((217019/1000000),(139623/250000)), ((1413/2500),(424137/500000)), ((89279/125000),1), ((31267/250000),(135723/500000)), ((124297/1000000),(225927/500000)), ((856223/1000000),1)]
def cutGroup3 : List Cut := [⟨23,7,false,(368857/500000)⟩, ⟨24,2,true,(555783/1000000)⟩, ⟨25,2,false,(171577/200000)⟩, ⟨26,4,false,(171577/200000)⟩, ⟨27,5,false,(436637/500000)⟩, ⟨28,12,true,(124297/1000000)⟩, ⟨29,1,true,(124297/1000000)⟩, ⟨30,3,true,(424801/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63387/500000),(144569/500000)), ((124581/1000000),(12943/25000)), ((555783/1000000),(171577/200000)), ((424801/1000000),(779467/1000000)), ((555783/1000000),(171577/200000)), ((1669/3125),(436637/500000)), ((463203/1000000),(774571/1000000)), ((168439/500000),(711679/1000000)), ((217019/1000000),(139623/250000)), ((1413/2500),(424137/500000)), ((89279/125000),1), ((31267/250000),(135723/500000)), ((124581/1000000),(225927/500000)), ((857817/1000000),1)]
def cutGroup4 : List Cut := [⟨31,7,false,(145601/200000)⟩, ⟨32,7,false,(711679/1000000)⟩, ⟨0,0,true,(63387/500000)⟩, ⟨33,1,true,(124581/1000000)⟩, ⟨34,0,false,(144569/500000)⟩, ⟨34,13,true,(857817/1000000)⟩, ⟨1,5,true,(1669/3125)⟩, ⟨35,12,true,(124581/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63387/500000),(144569/500000)), ((124581/1000000),(254017/500000)), ((555783/1000000),(857503/1000000)), ((424801/1000000),(97263/125000)), ((560039/1000000),(171577/200000)), ((1669/3125),(436637/500000)), ((463203/1000000),(774571/1000000)), ((168439/500000),(711679/1000000)), ((217019/1000000),(139623/250000)), ((1413/2500),(424137/500000)), ((747371/1000000),1), ((126823/1000000),(135723/500000)), ((124581/1000000),(110667/250000)), ((857817/1000000),1)]
def cutGroup5 : List Cut := [⟨36,1,false,(128819/250000)⟩, ⟨36,11,true,(126823/1000000)⟩, ⟨3,1,false,(254017/500000)⟩, ⟨4,2,false,(857503/1000000)⟩, ⟨4,10,true,(747371/1000000)⟩, ⟨5,3,false,(97263/125000)⟩, ⟨8,12,false,(110667/250000)⟩, ⟨9,4,true,(560039/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((63387/500000),(144569/500000)), ((124581/1000000),(254017/500000)), ((555783/1000000),(857503/1000000)), ((424801/1000000),(776249/1000000)), ((560039/1000000),(171577/200000)), ((1669/3125),(873177/1000000)), ((463203/1000000),(774571/1000000)), ((168681/500000),(65231/100000)), ((217019/1000000),(541299/1000000)), ((567927/1000000),(844793/1000000)), ((747371/1000000),1), ((126823/1000000),(268217/1000000)), ((124581/1000000),(110667/250000)), ((857817/1000000),1)]
def cutGroup6 : List Cut := [⟨9,11,false,(268217/1000000)⟩, ⟨10,3,false,(776249/1000000)⟩, ⟨37,5,false,(873177/1000000)⟩, ⟨11,7,false,(65231/100000)⟩, ⟨12,8,false,(541299/1000000)⟩, ⟨14,9,false,(844793/1000000)⟩, ⟨38,7,true,(168681/500000)⟩, ⟨15,9,true,(567927/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126889/1000000),(144569/500000)), ((124581/1000000),(254017/500000)), ((560039/1000000),(857503/1000000)), ((424801/1000000),(776249/1000000)), ((560039/1000000),(857503/1000000)), ((1669/3125),(873177/1000000)), ((92753/200000),(764753/1000000)), ((357821/1000000),(65231/100000)), ((217581/1000000),(541299/1000000)), ((567927/1000000),(844793/1000000)), ((747371/1000000),1), ((126889/1000000),(268217/1000000)), ((124581/1000000),(110667/250000)), ((857817/1000000),1)]
def cutGroup7 : List Cut := [⟨16,7,true,(357821/1000000)⟩, ⟨18,8,true,(217581/1000000)⟩, ⟨19,6,false,(764753/1000000)⟩, ⟨22,6,true,(92753/200000)⟩, ⟨24,2,true,(560039/1000000)⟩, ⟨24,4,false,(857503/1000000)⟩, ⟨39,0,true,(126889/1000000)⟩, ⟨40,11,true,(126889/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((5081/40000),(144569/500000)), ((124671/1000000),(254017/500000)), ((560039/1000000),(856783/1000000)), ((424971/1000000),(776249/1000000)), ((560039/1000000),(856783/1000000)), ((1669/3125),(436493/500000)), ((92753/200000),(764753/1000000)), ((357821/1000000),(65231/100000)), ((217581/1000000),(541299/1000000)), ((567927/1000000),(844793/1000000)), ((747371/1000000),1), ((126889/1000000),(268217/1000000)), ((15581/125000),(110667/250000)), ((857817/1000000),1)]
def cutGroup8 : List Cut := [⟨25,2,false,(856783/1000000)⟩, ⟨26,4,false,(856783/1000000)⟩, ⟨27,5,false,(436493/500000)⟩, ⟨28,12,true,(15581/125000)⟩, ⟨29,1,true,(15581/125000)⟩, ⟨30,3,true,(424971/1000000)⟩, ⟨0,0,true,(5081/40000)⟩, ⟨33,1,true,(124671/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((5081/40000),(289059/1000000)), ((124671/1000000),(126733/250000)), ((560039/1000000),(53547/62500)), ((424971/1000000),(776249/1000000)), ((560039/1000000),(856783/1000000)), ((534331/1000000),(436493/500000)), ((92753/200000),(764753/1000000)), ((357821/1000000),(65231/100000)), ((217581/1000000),(541299/1000000)), ((567927/1000000),(844793/1000000)), ((751843/1000000),1), ((127029/1000000),(268217/1000000)), ((124671/1000000),(110667/250000)), ((858163/1000000),1)]
def cutGroup9 : List Cut := [⟨34,0,false,(289059/1000000)⟩, ⟨34,13,true,(858163/1000000)⟩, ⟨1,5,true,(534331/1000000)⟩, ⟨35,12,true,(124671/1000000)⟩, ⟨36,11,true,(127029/1000000)⟩, ⟨3,1,false,(126733/250000)⟩, ⟨4,2,false,(53547/62500)⟩, ⟨4,10,true,(751843/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((5081/40000),(289059/1000000)), ((124671/1000000),(126733/250000)), ((560039/1000000),(53547/62500)), ((424971/1000000),(775813/1000000)), ((560593/1000000),(856783/1000000)), ((534331/1000000),(872971/1000000)), ((92753/200000),(764753/1000000)), ((357821/1000000),(321971/500000)), ((217581/1000000),(33699/62500)), ((567927/1000000),(844793/1000000)), ((751843/1000000),1), ((127029/1000000),(267833/1000000)), ((124671/1000000),(44159/100000)), ((858163/1000000),1)]
def cutGroup10 : List Cut := [⟨5,3,false,(194013/250000)⟩, ⟨8,12,false,(44159/100000)⟩, ⟨9,4,true,(560593/1000000)⟩, ⟨9,11,false,(267833/1000000)⟩, ⟨10,3,false,(775813/1000000)⟩, ⟨37,5,false,(872971/1000000)⟩, ⟨11,7,false,(321971/500000)⟩, ⟨12,8,false,(33699/62500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((5081/40000),(289059/1000000)), ((124671/1000000),(126733/250000)), ((560593/1000000),(53547/62500)), ((424971/1000000),(775813/1000000)), ((560593/1000000),(53547/62500)), ((534331/1000000),(872971/1000000)), ((92771/200000),(190943/250000)), ((358201/1000000),(321971/500000)), ((217671/1000000),(33699/62500)), ((113673/200000),(844367/1000000)), ((751843/1000000),1), ((127029/1000000),(267833/1000000)), ((124671/1000000),(44159/100000)), ((858163/1000000),1)]
def cutGroup11 : List Cut := [⟨14,9,false,(844367/1000000)⟩, ⟨15,9,true,(113673/200000)⟩, ⟨16,7,true,(358201/1000000)⟩, ⟨18,8,true,(217671/1000000)⟩, ⟨19,6,false,(190943/250000)⟩, ⟨22,6,true,(92771/200000)⟩, ⟨24,2,true,(560593/1000000)⟩, ⟨24,4,false,(53547/62500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨39,0,true,(25407/200000)⟩, ⟨25,2,false,(171331/200000)⟩, ⟨26,4,false,(171331/200000)⟩, ⟨27,5,false,(872949/1000000)⟩, ⟨30,3,true,(424983/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP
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
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  exact coordinate_bounds p hbox hs hstate52


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,8,5) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-172841983651/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-219496750047/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-526750977/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-7728714367/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2145379039/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-53653636401/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-21990224127/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-143979525259/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-35612305491/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-18937137391/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((9835715129/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-130560690599/1000000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-21409/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-45439774553/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩]) ht14 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (6,3,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,3,8,9⟩) ht20
      (by decide : Plucker.infer ⟨6,0,3,8,9⟩ tb20 = some (Bracket.fact (6,3,9) false))
  let tb21 := (Bracket.fact (6,3,9) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (32276474509/50000000000)⟩, ⟨168, false, (52587107893/125000000000)⟩, ⟨589, false, (659332429229/1000000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨489, false, (124706604659/200000000000)⟩, ⟨149, false, (12848899583/25000000000)⟩, ⟨148, false, (42055561147/62500000000)⟩, ⟨458, false, (340713804447/1000000000000)⟩, ⟨145, false, (27967125547/50000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨134, false, (51155952397/62500000000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨69, false, (318963263797/500000000000)⟩, ⟨19, false, (16469408163/50000000000)⟩, ⟨58, false, (87297013993/100000000000)⟩, ⟨15, false, (63899095767/100000000000)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨48, false, (40549/62500)⟩, ⟨14, false, (372957/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (138579926491/500000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22032874453/50000000000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (29931187479/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (215261562659/500000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (2844266089/25000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (17187220787/125000000000)⟩, ⟨35, true, (560593/1000000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (32276474509/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((32276474509/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,8) false (52587107893/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
              [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((52587107893/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (659332429229/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((659332429229/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (81458629481/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((81458629481/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (124706604659/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((124706604659/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (12848899583/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((12848899583/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (42055561147/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((42055561147/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (340713804447/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((340713804447/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (27967125547/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((27967125547/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (45749/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((45749/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (171331/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((171331/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (51155952397/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((51155952397/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (45749/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((45749/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (318963263797/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((318963263797/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (16469408163/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((16469408163/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (87297013993/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87297013993/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (63899095767/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((63899095767/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (208954881223/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((208954881223/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (40549/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((40549/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (372957/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((372957/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (138579926491/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((138579926491/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (171331/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((171331/200000))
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
    cost_seed p.domain hs (5,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (22032874453/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-22032874453/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (28669/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-28669/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (29931187479/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-29931187479/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (215261562659/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-215261562659/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (2844266089/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-2844266089/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,1) true (17187220787/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-17187220787/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (560593/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-560593/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (73515640791/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-73515640791/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (41045118777/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-41045118777/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(1,[14, 469]), (-1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(1,[135, 568]), (-1,[356, 158]), (-1,[358, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (1,[69, 479]), (-1,[79, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (-1,[69, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 1 6 8 9
def clause : Clause := [[(1,[168, 359]), (-1,[689, 135]), (-1,[189, 356]), (-1,[169, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(-1,[135, 689]), (1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 8 9 0 4 1 6
def clause : Clause := [[(-1,[14, 689]), (-1,[146, 89]), (1,[16, 489]), (-1,[46, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 8 9 3 5 1 6
def clause : Clause := [[(-1,[135, 689]), (-1,[156, 389]), (1,[136, 589]), (-1,[356, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (-1,[157, 489]), (-1,[147, 589]), (1,[457, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 8 9 5 1 6 7
def clause : Clause := [[(-1,[156, 789]), (-1,[167, 589]), (1,[567, 189]), (-1,[157, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,8,9) 6
def clause : Clause := [[(1,[589]), (-1,[568]), (-1,[689]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,0,6,7,9⟩
def clause : Clause := [[(-1,[46, 479]), (1,[47, 469]), (-1,[49, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 1 3 5 6 9
def clause : Clause := [[(-1,[356, 149]), (1,[569, 134]), (-1,[369, 145]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(-1,[356, 148]), (1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(-1,[146, 359]), (-1,[169, 345]), (1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.1
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.2
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 69, 47], ⟨14, true, (29977/100000)⟩⟩, ⟨.polynomial 1, [81, 69, 80, 73, 22], ⟨29, true, (106997/1000000)⟩⟩, ⟨.polynomial 2, [83, 57, 79, 65, 25], ⟨234, true, (129877/1000000)⟩⟩, ⟨.polynomial 3, [84, 57, 78, 67, 27], ⟨123, true, (60061/500000)⟩⟩, ⟨.polynomial 4, [0, 56, 67, 58, 18], ⟨138, true, (20687/200000)⟩⟩, ⟨.polynomial 5, [62, 0, 60, 59, 16], ⟨358, true, (96969/1000000)⟩⟩, ⟨.polynomial 6, [86, 48, 79, 67, 25], ⟨246, true, (1492/15625)⟩⟩, ⟨.polynomial 7, [80, 52, 79, 54, 28], ⟨469, true, (3791/31250)⟩⟩]
def state0 : List Endpoint := [⟨469, true, (3791/31250)⟩, ⟨246, true, (1492/15625)⟩, ⟨358, true, (96969/1000000)⟩, ⟨138, true, (20687/200000)⟩, ⟨123, true, (60061/500000)⟩, ⟨234, true, (129877/1000000)⟩, ⟨29, true, (106997/1000000)⟩, ⟨14, true, (29977/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 45, 2, 47, 18], ⟨568, true, (106923/1000000)⟩⟩, ⟨.polynomial 9, [8, 47, 80, 55, 17], ⟨17, true, (9623/100000)⟩⟩, ⟨.polynomial 10, [66, 48, 64, 56, 18], ⟨137, true, (37731/200000)⟩⟩, ⟨.polynomial 11, [50, 37, 2, 42, 12], ⟨569, true, (66293/500000)⟩⟩, ⟨.polynomial 12, [86, 52, 77, 67, 32], ⟨389, true, (50853/500000)⟩⟩, ⟨.polynomial 13, [68, 50, 8, 62, 19], ⟨358, true, (110213/1000000)⟩⟩, ⟨.polynomial 14, [86, 41, 80, 6, 29], ⟨479, true, (5943/50000)⟩⟩, ⟨.polynomial 15, [79, 88, 68, 95, 75, 92, 37], ⟨236, true, (99367/1000000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (99367/1000000)⟩, ⟨479, true, (5943/50000)⟩, ⟨358, true, (110213/1000000)⟩, ⟨389, true, (50853/500000)⟩, ⟨569, true, (66293/500000)⟩, ⟨137, true, (37731/200000)⟩, ⟨17, true, (9623/100000)⟩, ⟨568, true, (106923/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [42, 92, 81, 69, 83, 2, 25], ⟨68, true, (167931/1000000)⟩⟩, ⟨.polynomial 17, [43, 71, 46, 70, 48, 3, 26], ⟨168, true, (165629/1000000)⟩⟩, ⟨.polynomial 18, [45, 17, 84, 65, 85, 64, 23], ⟨67, true, (30389/250000)⟩⟩, ⟨.polynomial 19, [46, 81, 77, 66, 78, 65, 24], ⟨267, true, (153969/1000000)⟩⟩, ⟨.polynomial 20, [100, 8, 92, 80, 18, 70, 32], ⟨56, true, (10997/100000)⟩⟩, ⟨.polynomial 21, [75, 49, 16, 56, 7, 53, 24], ⟨367, true, (12953/125000)⟩⟩, ⟨.polynomial 22, [76, 48, 17, 10, 8, 53, 25], ⟨369, true, (16727/125000)⟩⟩, ⟨.polynomial 23, [22, 49, 70, 88, 96, 52, 27], ⟨16, true, (18817/125000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (18817/125000)⟩, ⟨369, true, (16727/125000)⟩, ⟨367, true, (12953/125000)⟩, ⟨56, true, (10997/100000)⟩, ⟨267, true, (153969/1000000)⟩, ⟨67, true, (30389/250000)⟩, ⟨168, true, (165629/1000000)⟩, ⟨68, true, (167931/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 50, 63, 11, 77, 53, 26], ⟨136, true, (4507/25000)⟩⟩, ⟨.polynomial 25, [76, 50, 63, 65, 71, 58, 25], ⟨457, true, (15073/125000)⟩⟩, ⟨.polynomial 26, [65, 51, 58, 59, 64, 52, 26], ⟨567, true, (23447/250000)⟩⟩, ⟨.polynomial 27, [100, 6, 77], ⟨45, true, (29597/100000)⟩⟩, ⟨.polynomial 28, [101, 4, 75], ⟨14, true, (42067/125000)⟩⟩, ⟨.polynomial 29, [102, 10, 73], ⟨47, true, (76889/250000)⟩⟩, ⟨.polynomial 30, [100, 20, 68], ⟨15, true, (28223/100000)⟩⟩, ⟨.polynomial 31, [12, 97, 58], ⟨69, true, (76889/250000)⟩⟩]
def state3 : List Endpoint := [⟨69, true, (76889/250000)⟩, ⟨15, true, (28223/100000)⟩, ⟨47, true, (76889/250000)⟩, ⟨14, true, (42067/125000)⟩, ⟨45, true, (29597/100000)⟩, ⟨567, true, (23447/250000)⟩, ⟨457, true, (15073/125000)⟩, ⟨136, true, (4507/25000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨69, true, (76889/250000)⟩, ⟨15, true, (28223/100000)⟩, ⟨47, true, (76889/250000)⟩, ⟨14, true, (42067/125000)⟩, ⟨45, true, (29597/100000)⟩, ⟨567, true, (23447/250000)⟩, ⟨457, true, (15073/125000)⟩, ⟨136, true, (4507/25000)⟩, ⟨16, true, (18817/125000)⟩, ⟨369, true, (16727/125000)⟩, ⟨367, true, (12953/125000)⟩, ⟨56, true, (10997/100000)⟩, ⟨267, true, (153969/1000000)⟩, ⟨67, true, (30389/250000)⟩, ⟨168, true, (165629/1000000)⟩, ⟨68, true, (167931/1000000)⟩, ⟨236, true, (99367/1000000)⟩, ⟨479, true, (5943/50000)⟩, ⟨358, true, (110213/1000000)⟩, ⟨569, true, (66293/500000)⟩, ⟨137, true, (37731/200000)⟩, ⟨568, true, (106923/1000000)⟩, ⟨246, true, (1492/15625)⟩, ⟨138, true, (20687/200000)⟩, ⟨234, true, (129877/1000000)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨149, false, (12848899583/25000000000)⟩, ⟨148, false, (42055561147/62500000000)⟩, ⟨458, false, (340713804447/1000000000000)⟩, ⟨145, false, (27967125547/50000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨19, false, (16469408163/50000000000)⟩, ⟨58, false, (87297013993/100000000000)⟩, ⟨15, false, (63899095767/100000000000)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨14, false, (372957/500000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (29931187479/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 27, 29, 32, 35, 37, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51, 53, 56, 57, 58, 59, 60, 62, 63, 64, 66, 68, 69, 70, 73, 75, 76, 78, 79, 80, 81, 82, 85, 86, 87, 89, 90, 92, 93, 94, 95, 98, 100, 102, 104, 105, 109, 110, 111, 112, 113] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [16, 66, 61], ⟨235, true, (285367/1000000)⟩⟩, ⟨.polynomial 33, [23, 13, 56], ⟨247, true, (342457/1000000)⟩⟩, ⟨.polynomial 34, [14, 67, 46], ⟨269, true, (339969/1000000)⟩⟩, ⟨.polynomial 35, [35, 23, 55], ⟨357, false, (23/40)⟩⟩, ⟨.polynomial 36, [10, 60, 56], ⟨145, true, (38323/125000)⟩⟩, ⟨.polynomial 37, [62, 59, 19], ⟨148, true, (351629/1000000)⟩⟩, ⟨.polynomial 38, [62, 23, 52], ⟨149, true, (15243/50000)⟩⟩, ⟨.polynomial 39, [59, 12, 55], ⟨156, true, (69947/250000)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (69947/250000)⟩, ⟨149, true, (15243/50000)⟩, ⟨148, true, (351629/1000000)⟩, ⟨145, true, (38323/125000)⟩, ⟨357, false, (23/40)⟩, ⟨269, true, (339969/1000000)⟩, ⟨247, true, (342457/1000000)⟩, ⟨235, true, (285367/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [29, 27, 51], ⟨589, true, (332509/1000000)⟩⟩, ⟨.polynomial 41, [33], ⟨123, true, (129877/1000000)⟩⟩, ⟨.polynomial 42, [11], ⟨13, true, (28223/100000)⟩⟩, ⟨.polynomial 43, [6], ⟨134, false, (86677/125000)⟩⟩, ⟨.polynomial 44, [74], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [53, 70, 21, 87, 52, 84], ⟨69, false, (307903/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [54, 71, 22, 88, 87, 7], ⟨469, true, (124537/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [55, 72, 23, 89, 51, 42], ⟨169, false, (85373/200000)⟩⟩]
def state5 : List Endpoint := [⟨169, false, (85373/200000)⟩, ⟨469, true, (124537/1000000)⟩, ⟨69, false, (307903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (86677/125000)⟩, ⟨13, true, (28223/100000)⟩, ⟨123, true, (129877/1000000)⟩, ⟨589, true, (332509/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [55, 1, 16, 90, 94, 83], ⟨246, true, (50841/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [56, 2, 17, 91, 55, 47, 67], ⟨156, false, (132059/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [55, 39, 33, 29, 97, 17, 87], ⟨236, true, (26001/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [5, 63, 89, 32, 23, 79, 77], ⟨457, true, (30913/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [6, 64, 90, 33, 93, 5], ⟨479, true, (3863/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [55, 81, 87, 4, 97, 23, 93], ⟨67, true, (60959/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [56, 82, 88, 5, 91, 85, 40], ⟨368, true, (5971/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [56, 8, 20, 6, 100, 26, 94], ⟨16, true, (93793/500000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (93793/500000)⟩, ⟨368, true, (5971/62500)⟩, ⟨67, true, (60959/500000)⟩, ⟨479, true, (3863/31250)⟩, ⟨457, true, (30913/250000)⟩, ⟨236, true, (26001/200000)⟩, ⟨156, false, (132059/250000)⟩, ⟨246, true, (50841/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [57, 3, 89, 22, 102, 63], ⟨47, false, (121159/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 4, 90, 23, 102, 28, 96], ⟨17, true, (59437/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [58, 18, 33, 87, 44, 77], ⟨568, true, (55669/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [23, 32, 37, 88, 90, 86, 80], ⟨468, true, (123083/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [58, 80, 84, 8, 15, 16], ⟨347, false, (51371/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [59, 81, 85, 9, 93, 61], ⟨357, false, (136989/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [60, 82, 86, 10, 59, 58], ⟨478, false, (505781/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [61, 83, 87, 11, 90, 57], ⟨578, false, (528247/1000000)⟩⟩]
def state7 : List Endpoint := [⟨578, false, (528247/1000000)⟩, ⟨478, false, (505781/1000000)⟩, ⟨357, false, (136989/250000)⟩, ⟨347, false, (51371/100000)⟩, ⟨468, true, (123083/1000000)⟩, ⟨568, true, (55669/500000)⟩, ⟨17, true, (59437/500000)⟩, ⟨47, false, (121159/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨578, false, (528247/1000000)⟩, ⟨478, false, (505781/1000000)⟩, ⟨357, false, (136989/250000)⟩, ⟨347, false, (51371/100000)⟩, ⟨468, true, (123083/1000000)⟩, ⟨568, true, (55669/500000)⟩, ⟨17, true, (59437/500000)⟩, ⟨47, false, (121159/200000)⟩, ⟨16, true, (93793/500000)⟩, ⟨368, true, (5971/62500)⟩, ⟨67, true, (60959/500000)⟩, ⟨479, true, (3863/31250)⟩, ⟨457, true, (30913/250000)⟩, ⟨236, true, (26001/200000)⟩, ⟨156, false, (132059/250000)⟩, ⟨246, true, (50841/500000)⟩, ⟨169, false, (85373/200000)⟩, ⟨469, true, (124537/1000000)⟩, ⟨69, false, (307903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (86677/125000)⟩, ⟨13, true, (28223/100000)⟩, ⟨123, true, (129877/1000000)⟩, ⟨589, true, (332509/1000000)⟩, ⟨148, true, (351629/1000000)⟩, ⟨145, true, (38323/125000)⟩, ⟨269, true, (339969/1000000)⟩, ⟨235, true, (285367/1000000)⟩, ⟨567, true, (23447/250000)⟩, ⟨369, true, (16727/125000)⟩, ⟨168, true, (165629/1000000)⟩, ⟨358, true, (110213/1000000)⟩, ⟨137, true, (37731/200000)⟩, ⟨138, true, (20687/200000)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨149, false, (12848899583/25000000000)⟩, ⟨145, false, (27967125547/50000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (29931187479/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 29, 31, 37, 41, 46, 50, 52, 55, 57, 58, 59, 62, 63, 64, 65, 66, 67, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [37, 54, 56, 12, 24, 53], ⟨178, true, (173853/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,9, false⟩, [2, 49, 5, 56, 59, 53, 24], ⟨569, true, (137039/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [16, 53, 30, 56, 29, 24, 15], ⟨237, true, (78637/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [3, 51, 8, 31, 30, 0, 72], ⟨236, true, (140413/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [4, 52, 9, 32, 66, 36, 37], ⟨136, true, (28171/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [21, 52, 54, 56, 30, 65, 63], ⟨457, true, (139533/1000000)⟩⟩, ⟨.polynomial 0, [80, 14, 63], ⟨14, true, (186793/500000)⟩⟩, ⟨.polynomial 45, [79, 13, 61], ⟨15, true, (152437/500000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (152437/500000)⟩, ⟨14, true, (186793/500000)⟩, ⟨457, true, (139533/1000000)⟩, ⟨136, true, (28171/125000)⟩, ⟨236, true, (140413/1000000)⟩, ⟨237, true, (78637/500000)⟩, ⟨569, true, (137039/1000000)⟩, ⟨178, true, (173853/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [18, 78, 55], ⟨69, true, (153959/500000)⟩⟩, ⟨.polynomial 47, [5, 75, 70], ⟨235, true, (326413/1000000)⟩⟩, ⟨.polynomial 48, [71, 39, 8], ⟨359, true, (72771/200000)⟩⟩, ⟨.polynomial 49, [5, 67, 65], ⟨145, true, (325533/1000000)⟩⟩, ⟨.polynomial 50, [69, 16, 42], ⟨148, true, (23857/62500)⟩⟩, ⟨.polynomial 51, [69, 24, 62], ⟨149, true, (19351/62500)⟩⟩, ⟨.polynomial 52, [69, 18, 62], ⟨478, true, (309083/1000000)⟩⟩, ⟨.polynomial 53, [19, 32, 61], ⟨489, true, (17031/50000)⟩⟩]
def state9 : List Endpoint := [⟨489, true, (17031/50000)⟩, ⟨478, true, (309083/1000000)⟩, ⟨149, true, (19351/62500)⟩, ⟨148, true, (23857/62500)⟩, ⟨145, true, (325533/1000000)⟩, ⟨359, true, (72771/200000)⟩, ⟨235, true, (326413/1000000)⟩, ⟨69, true, (153959/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [21, 14, 62], ⟨589, true, (341377/1000000)⟩⟩, ⟨.polynomial 55, [16, 66, 62], ⟨189, true, (359853/1000000)⟩⟩, ⟨.polynomial 3, [96, 80, 39, 8, 62], ⟨123, true, (1143/6250)⟩⟩, ⟨.polynomial 4, [0, 50, 88, 81, 61], ⟨138, true, (115709/1000000)⟩⟩, ⟨.polynomial 5, [84, 0, 83, 82, 40], ⟨358, true, (58499/500000)⟩⟩, ⟨.polynomial 56, [95, 32, 94, 76, 28], ⟨469, true, (62759/500000)⟩⟩, ⟨.polynomial 14, [95, 69, 92, 0, 40], ⟨479, true, (30941/250000)⟩⟩, ⟨.polynomial 17, [69, 85, 5, 84, 73, 2, 61], ⟨168, true, (22311/125000)⟩⟩]
def state10 : List Endpoint := [⟨168, true, (22311/125000)⟩, ⟨479, true, (30941/250000)⟩, ⟨469, true, (62759/500000)⟩, ⟨358, true, (58499/500000)⟩, ⟨138, true, (115709/1000000)⟩, ⟨123, true, (1143/6250)⟩, ⟨189, true, (359853/1000000)⟩, ⟨589, true, (341377/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [12, 33, 11, 85, 83, 19, 59], ⟨346, true, (3359/31250)⟩⟩, ⟨.polynomial 18, [72, 18, 95, 82, 16, 81, 61], ⟨67, true, (28029/200000)⟩⟩, ⟨.polynomial 19, [73, 94, 91, 83, 52, 82, 62], ⟨267, true, (165001/1000000)⟩⟩, ⟨.polynomial 58, [88, 13, 56, 15, 16, 84, 47], ⟨569, true, (76573/500000)⟩⟩, ⟨.polynomial 59, [75, 16, 80, 85, 0, 84, 64], ⟨567, true, (25861/250000)⟩⟩, ⟨.polynomial 21, [91, 77, 9, 0, 8, 80, 64], ⟨367, true, (26821/250000)⟩⟩, ⟨.polynomial 22, [92, 76, 10, 2, 9, 80, 65], ⟨369, true, (141059/1000000)⟩⟩, ⟨.polynomial 25, [19, 76, 85, 15, 87, 14, 65], ⟨457, true, (2268/15625)⟩⟩]
def state11 : List Endpoint := [⟨457, true, (2268/15625)⟩, ⟨369, true, (141059/1000000)⟩, ⟨367, true, (26821/250000)⟩, ⟨567, true, (25861/250000)⟩, ⟨569, true, (76573/500000)⟩, ⟨267, true, (165001/1000000)⟩, ⟨67, true, (28029/200000)⟩, ⟨346, true, (3359/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨457, true, (2268/15625)⟩, ⟨369, true, (141059/1000000)⟩, ⟨367, true, (26821/250000)⟩, ⟨567, true, (25861/250000)⟩, ⟨569, true, (76573/500000)⟩, ⟨267, true, (165001/1000000)⟩, ⟨67, true, (28029/200000)⟩, ⟨346, true, (3359/31250)⟩, ⟨168, true, (22311/125000)⟩, ⟨479, true, (30941/250000)⟩, ⟨358, true, (58499/500000)⟩, ⟨138, true, (115709/1000000)⟩, ⟨123, true, (1143/6250)⟩, ⟨478, true, (309083/1000000)⟩, ⟨235, true, (326413/1000000)⟩, ⟨15, true, (152437/500000)⟩, ⟨14, true, (186793/500000)⟩, ⟨136, true, (28171/125000)⟩, ⟨578, false, (528247/1000000)⟩, ⟨357, false, (136989/250000)⟩, ⟨347, false, (51371/100000)⟩, ⟨468, true, (123083/1000000)⟩, ⟨47, false, (121159/200000)⟩, ⟨246, true, (50841/500000)⟩, ⟨69, false, (307903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨137, true, (37731/200000)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨149, false, (12848899583/25000000000)⟩, ⟨145, false, (27967125547/50000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (29931187479/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 22, 24, 25, 27, 32, 34, 35, 36, 39, 47, 50, 51, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [6, 61, 40], ⟨69, true, (65229/200000)⟩⟩, ⟨.polynomial 33, [24, 6, 48], ⟨247, true, (359683/1000000)⟩⟩, ⟨.polynomial 34, [7, 58, 42], ⟨269, true, (351001/1000000)⟩⟩, ⟨.polynomial 60, [55, 5, 6], ⟨357, true, (18983/62500)⟩⟩, ⟨.polynomial 61, [56, 5, 8], ⟨359, true, (77441/200000)⟩⟩, ⟨.polynomial 36, [5, 53, 51], ⟨145, true, (20697/62500)⟩⟩, ⟨.polynomial 37, [55, 27, 14], ⟨148, true, (394571/1000000)⟩⟩, ⟨.polynomial 39, [53, 10, 51], ⟨156, true, (72361/250000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (72361/250000)⟩, ⟨148, true, (394571/1000000)⟩, ⟨145, true, (20697/62500)⟩, ⟨359, true, (77441/200000)⟩, ⟨357, true, (18983/62500)⟩, ⟨269, true, (351001/1000000)⟩, ⟨247, true, (359683/1000000)⟩, ⟨69, true, (65229/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 42, [23], ⟨13, true, (152437/500000)⟩⟩, ⟨.polynomial 43, [3], ⟨134, false, (41803/62500)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [32, 57, 16, 75, 74, 19], ⟨469, true, (6277/50000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [47, 0, 10, 76, 79, 69], ⟨246, true, (101879/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [36, 52, 73, 18, 76, 1], ⟨479, true, (15471/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [47, 64, 70, 1, 73, 67, 23], ⟨368, true, (96543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [47, 1, 70, 12, 82, 50], ⟨47, false, (302811/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [48, 2, 71, 13, 82, 31, 77], ⟨17, true, (122811/1000000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (122811/1000000)⟩, ⟨47, false, (302811/500000)⟩, ⟨368, true, (96543/1000000)⟩, ⟨479, true, (15471/125000)⟩, ⟨246, true, (101879/1000000)⟩, ⟨469, true, (6277/50000)⟩, ⟨134, false, (41803/62500)⟩, ⟨13, true, (152437/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [36, 63, 18, 23, 7, 32, 0], ⟨16, true, (208143/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [49, 9, 34, 69, 27, 62], ⟨568, true, (14359/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [37, 21, 20, 70, 72, 68, 31], ⟨468, true, (129673/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [49, 65, 67, 19, 44, 9], ⟨347, false, (15541/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [50, 66, 68, 20, 13, 65], ⟨178, true, (180993/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [49, 29, 3, 13, 35, 33, 81], ⟨236, true, (156819/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [40, 63, 4, 25, 75, 48, 33], ⟨136, true, (116691/500000)⟩⟩, ⟨.polynomial 0, [88, 6, 72], ⟨14, true, (394143/1000000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (394143/1000000)⟩, ⟨136, true, (116691/500000)⟩, ⟨236, true, (156819/1000000)⟩, ⟨178, true, (180993/1000000)⟩, ⟨347, false, (15541/31250)⟩, ⟨468, true, (129673/1000000)⟩, ⟨568, true, (14359/125000)⟩, ⟨16, true, (208143/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 45, [87, 8, 70], ⟨15, true, (308811/1000000)⟩⟩, ⟨.polynomial 47, [3, 82, 77], ⟨235, true, (342819/1000000)⟩⟩, ⟨.polynomial 50, [75, 7, 34], ⟨148, true, (401161/1000000)⟩⟩, ⟨.polynomial 51, [75, 14, 69], ⟨149, true, (38721/125000)⟩⟩, ⟨.polynomial 52, [75, 9, 69], ⟨478, true, (315673/1000000)⟩⟩, ⟨.polynomial 53, [10, 18, 68], ⟨489, true, (348213/1000000)⟩⟩, ⟨.polynomial 54, [12, 34, 69], ⟨589, true, (180509/500000)⟩⟩, ⟨.polynomial 55, [10, 73, 69], ⟨189, true, (366993/1000000)⟩⟩]
def state15 : List Endpoint := [⟨189, true, (366993/1000000)⟩, ⟨589, true, (180509/500000)⟩, ⟨489, true, (348213/1000000)⟩, ⟨478, true, (315673/1000000)⟩, ⟨149, true, (38721/125000)⟩, ⟨148, true, (401161/1000000)⟩, ⟨235, true, (342819/1000000)⟩, ⟨15, true, (308811/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 3, [101, 85, 23, 6, 69], ⟨123, true, (197347/1000000)⟩⟩, ⟨.polynomial 4, [0, 43, 93, 86, 68], ⟨138, true, (119717/1000000)⟩⟩, ⟨.polynomial 5, [89, 0, 88, 87, 24], ⟨358, true, (61077/500000)⟩⟩, ⟨.polynomial 56, [100, 22, 99, 82, 20], ⟨469, true, (125577/1000000)⟩⟩, ⟨.polynomial 14, [100, 76, 97, 0, 60], ⟨479, true, (123773/1000000)⟩⟩, ⟨.polynomial 17, [76, 90, 5, 89, 80, 2, 68], ⟨168, true, (2267/12500)⟩⟩, ⟨.polynomial 57, [32, 24, 11, 90, 88, 15, 66], ⟨346, true, (27923/250000)⟩⟩, ⟨.polynomial 18, [79, 15, 100, 88, 38, 87, 68], ⟨67, true, (147163/1000000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (147163/1000000)⟩, ⟨346, true, (27923/250000)⟩, ⟨168, true, (2267/12500)⟩, ⟨479, true, (123773/1000000)⟩, ⟨469, true, (125577/1000000)⟩, ⟨358, true, (61077/500000)⟩, ⟨138, true, (119717/1000000)⟩, ⟨123, true, (197347/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨67, true, (147163/1000000)⟩, ⟨346, true, (27923/250000)⟩, ⟨168, true, (2267/12500)⟩, ⟨479, true, (123773/1000000)⟩, ⟨358, true, (61077/500000)⟩, ⟨138, true, (119717/1000000)⟩, ⟨123, true, (197347/1000000)⟩, ⟨589, true, (180509/500000)⟩, ⟨489, true, (348213/1000000)⟩, ⟨478, true, (315673/1000000)⟩, ⟨149, true, (38721/125000)⟩, ⟨148, true, (401161/1000000)⟩, ⟨235, true, (342819/1000000)⟩, ⟨15, true, (308811/1000000)⟩, ⟨14, true, (394143/1000000)⟩, ⟨347, false, (15541/31250)⟩, ⟨468, true, (129673/1000000)⟩, ⟨47, false, (302811/500000)⟩, ⟨368, true, (96543/1000000)⟩, ⟨246, true, (101879/1000000)⟩, ⟨134, false, (41803/62500)⟩, ⟨145, true, (20697/62500)⟩, ⟨359, true, (77441/200000)⟩, ⟨357, true, (18983/62500)⟩, ⟨269, true, (351001/1000000)⟩, ⟨369, true, (141059/1000000)⟩, ⟨367, true, (26821/250000)⟩, ⟨578, false, (528247/1000000)⟩, ⟨357, false, (136989/250000)⟩, ⟨69, false, (307903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨137, true, (37731/200000)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨149, false, (12848899583/25000000000)⟩, ⟨145, false, (27967125547/50000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (29931187479/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 25, 26, 28, 30, 34, 35, 36, 37, 41, 42, 58, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 19, [45, 64, 61, 54, 24, 53, 34], ⟨267, true, (83499/500000)⟩⟩, ⟨.polynomial 62, [58, 54, 27, 22, 24, 55, 21], ⟨567, true, (2707/25000)⟩⟩, ⟨.polynomial 63, [59, 13, 20, 23, 6, 56, 22], ⟨568, true, (120563/1000000)⟩⟩, ⟨.polynomial 58, [60, 13, 28, 24, 25, 57, 23], ⟨569, true, (667/4000)⟩⟩, ⟨.polynomial 21, [62, 50, 9, 2, 8, 53, 37], ⟨367, true, (27273/250000)⟩⟩, ⟨.polynomial 22, [63, 49, 10, 1, 9, 53, 38], ⟨369, true, (145577/1000000)⟩⟩, ⟨.polynomial 25, [27, 49, 57, 14, 59, 13, 38], ⟨457, true, (29977/200000)⟩⟩, ⟨.polynomial 31, [7, 73, 52], ⟨69, true, (333163/1000000)⟩⟩]
def state17 : List Endpoint := [⟨69, true, (333163/1000000)⟩, ⟨457, true, (29977/200000)⟩, ⟨369, true, (145577/1000000)⟩, ⟨367, true, (27273/250000)⟩, ⟨569, true, (667/4000)⟩, ⟨568, true, (120563/1000000)⟩, ⟨567, true, (2707/25000)⟩, ⟨267, true, (83499/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 33, [27, 7, 60], ⟨247, true, (361877/1000000)⟩⟩, ⟨.polynomial 34, [8, 70, 54], ⟨269, true, (176499/500000)⟩⟩, ⟨.polynomial 60, [67, 5, 8], ⟨357, true, (77593/250000)⟩⟩, ⟨.polynomial 61, [68, 5, 7], ⟨359, true, (405327/1000000)⟩⟩, ⟨.polynomial 36, [5, 65, 63], ⟨145, true, (67177/200000)⟩⟩, ⟨.polynomial 37, [67, 29, 15], ⟨148, true, (404033/1000000)⟩⟩, ⟨.polynomial 38, [67, 17, 61], ⟨149, true, (309773/1000000)⟩⟩, ⟨.polynomial 39, [66, 13, 64], ⟨156, true, (7357/25000)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (7357/25000)⟩, ⟨149, true, (309773/1000000)⟩, ⟨148, true, (404033/1000000)⟩, ⟨145, true, (67177/200000)⟩, ⟨359, true, (405327/1000000)⟩, ⟨357, true, (77593/250000)⟩, ⟨269, true, (176499/500000)⟩, ⟨247, true, (361877/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [13, 12, 60], ⟨589, true, (380313/1000000)⟩⟩, ⟨.polynomial 42, [30], ⟨13, true, (308811/1000000)⟩⟩, ⟨.polynomial 43, [5], ⟨134, false, (132823/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [36, 71, 19, 89, 88, 22], ⟨469, true, (62789/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [61, 0, 12, 90, 93, 83], ⟨246, true, (101887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [60, 77, 83, 0, 86, 80, 25], ⟨368, true, (12163/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [60, 25, 83, 13, 95, 63], ⟨47, false, (37851/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [61, 26, 84, 14, 95, 37, 90], ⟨17, true, (24999/200000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (24999/200000)⟩, ⟨47, false, (37851/62500)⟩, ⟨368, true, (12163/125000)⟩, ⟨246, true, (101887/1000000)⟩, ⟨469, true, (62789/500000)⟩, ⟨134, false, (132823/200000)⟩, ⟨13, true, (308811/1000000)⟩, ⟨589, true, (380313/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [39, 76, 19, 25, 6, 38, 0], ⟨16, true, (21841/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [53, 23, 20, 82, 84, 80, 34], ⟨468, true, (16349/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [61, 77, 79, 19, 56, 7], ⟨347, false, (494153/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [62, 78, 80, 20, 13, 77], ⟨178, true, (91283/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [61, 30, 25, 12, 40, 34, 93], ⟨236, true, (164063/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [56, 75, 26, 27, 87, 60, 34], ⟨136, true, (47311/200000)⟩⟩, ⟨.polynomial 0, [100, 5, 84], ⟨14, true, (40441/100000)⟩⟩, ⟨.polynomial 45, [99, 7, 82], ⟨15, true, (62199/200000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (62199/200000)⟩, ⟨14, true, (40441/100000)⟩, ⟨136, true, (47311/200000)⟩, ⟨236, true, (164063/1000000)⟩, ⟨178, true, (91283/500000)⟩, ⟨347, false, (494153/1000000)⟩, ⟨468, true, (16349/125000)⟩, ⟨16, true, (21841/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨15, true, (62199/200000)⟩, ⟨14, true, (40441/100000)⟩, ⟨136, true, (47311/200000)⟩, ⟨236, true, (164063/1000000)⟩, ⟨178, true, (91283/500000)⟩, ⟨347, false, (494153/1000000)⟩, ⟨468, true, (16349/125000)⟩, ⟨47, false, (37851/62500)⟩, ⟨368, true, (12163/125000)⟩, ⟨246, true, (101887/1000000)⟩, ⟨469, true, (62789/500000)⟩, ⟨134, false, (132823/200000)⟩, ⟨13, true, (308811/1000000)⟩, ⟨589, true, (380313/1000000)⟩, ⟨149, true, (309773/1000000)⟩, ⟨145, true, (67177/200000)⟩, ⟨359, true, (405327/1000000)⟩, ⟨357, true, (77593/250000)⟩, ⟨269, true, (176499/500000)⟩, ⟨369, true, (145577/1000000)⟩, ⟨367, true, (27273/250000)⟩, ⟨168, true, (2267/12500)⟩, ⟨479, true, (123773/1000000)⟩, ⟨358, true, (61077/500000)⟩, ⟨357, false, (136989/250000)⟩, ⟨69, false, (307903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨149, false, (12848899583/25000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (29931187479/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 26, 27, 34, 35, 36, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 47, [3, 56, 51], ⟨235, true, (350063/1000000)⟩⟩, ⟨.polynomial 50, [49, 7, 22], ⟨148, true, (12661/31250)⟩⟩, ⟨.polynomial 52, [48, 8, 42], ⟨478, true, (39599/125000)⟩⟩, ⟨.polynomial 53, [9, 13, 41], ⟨489, true, (34937/100000)⟩⟩, ⟨.polynomial 55, [8, 45, 41], ⟨189, true, (184283/500000)⟩⟩, ⟨.polynomial 3, [73, 57, 17, 4, 41], ⟨123, true, (100767/500000)⟩⟩, ⟨.polynomial 4, [0, 29, 65, 58, 40], ⟨138, true, (60903/500000)⟩⟩, ⟨.polynomial 5, [61, 0, 60, 59, 18], ⟨358, true, (30869/250000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (30869/250000)⟩, ⟨138, true, (60903/500000)⟩, ⟨123, true, (100767/500000)⟩, ⟨189, true, (184283/500000)⟩, ⟨489, true, (34937/100000)⟩, ⟨478, true, (39599/125000)⟩, ⟨148, true, (12661/31250)⟩, ⟨235, true, (350063/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [72, 30, 71, 54, 15], ⟨469, true, (125579/1000000)⟩⟩, ⟨.polynomial 14, [72, 48, 69, 0, 34], ⟨479, true, (61887/500000)⟩⟩, ⟨.polynomial 17, [48, 62, 5, 61, 52, 2, 40], ⟨168, true, (11379/62500)⟩⟩, ⟨.polynomial 57, [26, 19, 9, 62, 60, 13, 39], ⟨346, true, (14173/125000)⟩⟩, ⟨.polynomial 19, [51, 70, 67, 60, 30, 59, 41], ⟨267, true, (167359/1000000)⟩⟩, ⟨.polynomial 62, [64, 60, 33, 28, 30, 61, 24], ⟨567, true, (111661/1000000)⟩⟩, ⟨.polynomial 63, [65, 12, 22, 29, 6, 62, 25], ⟨568, true, (123239/1000000)⟩⟩, ⟨.polynomial 58, [66, 29, 34, 30, 31, 63, 26], ⟨569, true, (173767/1000000)⟩⟩]
def state22 : List Endpoint := [⟨569, true, (173767/1000000)⟩, ⟨568, true, (123239/1000000)⟩, ⟨567, true, (111661/1000000)⟩, ⟨267, true, (167359/1000000)⟩, ⟨346, true, (14173/125000)⟩, ⟨168, true, (11379/62500)⟩, ⟨479, true, (61887/500000)⟩, ⟨469, true, (125579/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [68, 56, 9, 2, 8, 59, 44], ⟨367, true, (55013/500000)⟩⟩, ⟨.polynomial 22, [69, 55, 10, 1, 9, 59, 45], ⟨369, true, (147507/1000000)⟩⟩, ⟨.polynomial 25, [33, 55, 63, 14, 65, 31, 45], ⟨457, true, (76757/500000)⟩⟩, ⟨.polynomial 33, [28, 6, 65], ⟨247, true, (181123/500000)⟩⟩, ⟨.polynomial 34, [7, 75, 59], ⟨269, true, (353359/1000000)⟩⟩, ⟨.polynomial 64, [9, 23, 69], ⟨134, true, (442939/1000000)⟩⟩, ⟨.polynomial 60, [73, 5, 8], ⟨357, true, (314687/1000000)⟩⟩, ⟨.polynomial 61, [74, 5, 7], ⟨359, true, (207137/500000)⟩⟩]
def state23 : List Endpoint := [⟨359, true, (207137/500000)⟩, ⟨357, true, (314687/1000000)⟩, ⟨134, true, (442939/1000000)⟩, ⟨269, true, (353359/1000000)⟩, ⟨247, true, (181123/500000)⟩, ⟨457, true, (76757/500000)⟩, ⟨369, true, (147507/1000000)⟩, ⟨367, true, (55013/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 36, [5, 71, 69], ⟨145, true, (169757/500000)⟩⟩, ⟨.polynomial 37, [73, 31, 14], ⟨148, true, (12683/31250)⟩⟩, ⟨.polynomial 38, [73, 16, 67], ⟨149, true, (154887/500000)⟩⟩, ⟨.polynomial 39, [72, 13, 70], ⟨156, true, (297661/1000000)⟩⟩, ⟨.polynomial 40, [13, 12, 66], ⟨589, true, (195003/500000)⟩⟩, ⟨.polynomial 42, [29], ⟨13, true, (62199/200000)⟩⟩, ⟨.polynomial 43, [5], ⟨134, false, (330243/500000)⟩⟩, ⟨.polynomial 43, [9], ⟨145, false, (557061/1000000)⟩⟩]
def state24 : List Endpoint := [⟨145, false, (557061/1000000)⟩, ⟨134, false, (330243/500000)⟩, ⟨13, true, (62199/200000)⟩, ⟨589, true, (195003/500000)⟩, ⟨156, true, (297661/1000000)⟩, ⟨149, true, (154887/500000)⟩, ⟨148, true, (12683/31250)⟩, ⟨145, true, (169757/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [65, 82, 88, 41, 91, 85, 24], ⟨368, true, (39/400)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [65, 23, 88, 13, 99, 34, 94], ⟨17, true, (25217/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [39, 80, 17, 22, 4, 35, 0], ⟨16, true, (44571/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [59, 21, 18, 86, 88, 84, 32], ⟨468, true, (65491/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [4, 81, 83, 17, 62, 5], ⟨347, false, (491039/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [5, 82, 84, 18, 91, 68], ⟨357, false, (546691/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [6, 83, 85, 19, 16, 90], ⟨137, true, (189809/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [7, 84, 86, 20, 88, 67], ⟨578, false, (263537/500000)⟩⟩]
def state25 : List Endpoint := [⟨578, false, (263537/500000)⟩, ⟨137, true, (189809/1000000)⟩, ⟨357, false, (546691/1000000)⟩, ⟨347, false, (491039/1000000)⟩, ⟨468, true, (65491/500000)⟩, ⟨16, true, (44571/200000)⟩, ⟨17, true, (25217/200000)⟩, ⟨368, true, (39/400)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨578, false, (263537/500000)⟩, ⟨137, true, (189809/1000000)⟩, ⟨357, false, (546691/1000000)⟩, ⟨347, false, (491039/1000000)⟩, ⟨468, true, (65491/500000)⟩, ⟨16, true, (44571/200000)⟩, ⟨17, true, (25217/200000)⟩, ⟨368, true, (39/400)⟩, ⟨145, false, (557061/1000000)⟩, ⟨134, false, (330243/500000)⟩, ⟨13, true, (62199/200000)⟩, ⟨589, true, (195003/500000)⟩, ⟨156, true, (297661/1000000)⟩, ⟨149, true, (154887/500000)⟩, ⟨148, true, (12683/31250)⟩, ⟨145, true, (169757/500000)⟩, ⟨359, true, (207137/500000)⟩, ⟨357, true, (314687/1000000)⟩, ⟨269, true, (353359/1000000)⟩, ⟨457, true, (76757/500000)⟩, ⟨369, true, (147507/1000000)⟩, ⟨367, true, (55013/500000)⟩, ⟨568, true, (123239/1000000)⟩, ⟨567, true, (111661/1000000)⟩, ⟨168, true, (11379/62500)⟩, ⟨479, true, (61887/500000)⟩, ⟨469, true, (125579/1000000)⟩, ⟨358, true, (30869/250000)⟩, ⟨138, true, (60903/500000)⟩, ⟨123, true, (100767/500000)⟩, ⟨235, true, (350063/1000000)⟩, ⟨246, true, (101887/1000000)⟩, ⟨69, false, (307903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨149, false, (12848899583/25000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (29931187479/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 26, 29, 30, 31, 32, 33, 34, 39, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [8, 52, 54, 19, 14, 51], ⟨178, true, (91809/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [36, 25, 23, 13, 31, 30, 67], ⟨236, true, (83437/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [2, 49, 24, 25, 61, 3, 30], ⟨136, true, (238667/1000000)⟩⟩, ⟨.polynomial 0, [74, 8, 58], ⟨14, true, (81771/200000)⟩⟩, ⟨.polynomial 45, [73, 10, 56], ⟨15, true, (62417/200000)⟩⟩, ⟨.polynomial 47, [3, 68, 63], ⟨235, true, (176437/500000)⟩⟩, ⟨.polynomial 50, [61, 10, 30], ⟨148, true, (203023/500000)⟩⟩, ⟨.polynomial 52, [60, 11, 54], ⟨478, true, (158491/500000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (158491/500000)⟩, ⟨148, true, (203023/500000)⟩, ⟨235, true, (176437/500000)⟩, ⟨15, true, (62417/200000)⟩, ⟨14, true, (81771/200000)⟩, ⟨136, true, (238667/1000000)⟩, ⟨236, true, (83437/500000)⟩, ⟨178, true, (91809/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 53, [12, 34, 53], ⟨489, true, (349561/1000000)⟩⟩, ⟨.polynomial 55, [8, 57, 53], ⟨189, true, (184809/500000)⟩⟩, ⟨.polynomial 3, [85, 69, 20, 4, 53], ⟨123, true, (203447/1000000)⟩⟩, ⟨.polynomial 4, [0, 38, 77, 70, 52], ⟨138, true, (30623/250000)⟩⟩, ⟨.polynomial 5, [73, 0, 72, 71, 21], ⟨358, true, (124303/1000000)⟩⟩, ⟨.polynomial 17, [58, 72, 3, 71, 62, 0, 50], ⟨168, true, (182513/1000000)⟩⟩, ⟨.polynomial 57, [29, 21, 7, 72, 70, 11, 49], ⟨346, true, (114243/1000000)⟩⟩, ⟨.polynomial 19, [61, 80, 77, 70, 33, 69, 51], ⟨267, true, (2616/15625)⟩⟩]
def state27 : List Endpoint := [⟨267, true, (2616/15625)⟩, ⟨346, true, (114243/1000000)⟩, ⟨168, true, (182513/1000000)⟩, ⟨358, true, (124303/1000000)⟩, ⟨138, true, (30623/250000)⟩, ⟨123, true, (203447/1000000)⟩, ⟨189, true, (184809/500000)⟩, ⟨489, true, (349561/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 62, [74, 70, 37, 31, 33, 71, 25], ⟨567, true, (113961/1000000)⟩⟩, ⟨.polynomial 63, [75, 10, 24, 32, 4, 72, 26], ⟨568, true, (62397/500000)⟩⟩, ⟨.polynomial 58, [76, 31, 38, 33, 34, 73, 27], ⟨569, true, (177773/1000000)⟩⟩, ⟨.polynomial 21, [78, 66, 7, 2, 6, 69, 54], ⟨367, true, (110561/1000000)⟩⟩, ⟨.polynomial 22, [79, 65, 8, 1, 7, 69, 55], ⟨369, true, (148539/1000000)⟩⟩, ⟨.polynomial 25, [36, 65, 73, 12, 75, 32, 55], ⟨457, true, (7773/50000)⟩⟩, ⟨.polynomial 33, [53, 6, 75], ⟨247, true, (362311/1000000)⟩⟩, ⟨.polynomial 34, [7, 85, 69], ⟨269, true, (22089/62500)⟩⟩]
def state28 : List Endpoint := [⟨269, true, (22089/62500)⟩, ⟨247, true, (362311/1000000)⟩, ⟨457, true, (7773/50000)⟩, ⟨369, true, (148539/1000000)⟩, ⟨367, true, (110561/1000000)⟩, ⟨569, true, (177773/1000000)⟩, ⟨568, true, (62397/500000)⟩, ⟨567, true, (113961/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 64, [9, 21, 79], ⟨134, true, (44591/100000)⟩⟩, ⟨.polynomial 60, [83, 5, 8], ⟨357, true, (158761/500000)⟩⟩, ⟨.polynomial 61, [84, 5, 7], ⟨359, true, (26207/62500)⟩⟩, ⟨.polynomial 36, [5, 81, 79], ⟨145, true, (17073/50000)⟩⟩, ⟨.polynomial 37, [83, 32, 14], ⟨148, true, (81299/200000)⟩⟩, ⟨.polynomial 39, [81, 12, 79], ⟨156, true, (299961/1000000)⟩⟩, ⟨.polynomial 40, [12, 11, 75], ⟨589, true, (395567/1000000)⟩⟩, ⟨.polynomial 42, [26], ⟨13, true, (62417/200000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (62417/200000)⟩, ⟨589, true, (395567/1000000)⟩, ⟨156, true, (299961/1000000)⟩, ⟨148, true, (81299/200000)⟩, ⟨145, true, (17073/50000)⟩, ⟨359, true, (26207/62500)⟩, ⟨357, true, (158761/500000)⟩, ⟨134, true, (44591/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨13, true, (62417/200000)⟩, ⟨589, true, (395567/1000000)⟩, ⟨156, true, (299961/1000000)⟩, ⟨148, true, (81299/200000)⟩, ⟨145, true, (17073/50000)⟩, ⟨359, true, (26207/62500)⟩, ⟨357, true, (158761/500000)⟩, ⟨134, true, (44591/100000)⟩, ⟨269, true, (22089/62500)⟩, ⟨247, true, (362311/1000000)⟩, ⟨457, true, (7773/50000)⟩, ⟨369, true, (148539/1000000)⟩, ⟨367, true, (110561/1000000)⟩, ⟨568, true, (62397/500000)⟩, ⟨567, true, (113961/1000000)⟩, ⟨346, true, (114243/1000000)⟩, ⟨168, true, (182513/1000000)⟩, ⟨358, true, (124303/1000000)⟩, ⟨138, true, (30623/250000)⟩, ⟨123, true, (203447/1000000)⟩, ⟨478, true, (158491/500000)⟩, ⟨235, true, (176437/500000)⟩, ⟨14, true, (81771/200000)⟩, ⟨357, false, (546691/1000000)⟩, ⟨347, false, (491039/1000000)⟩, ⟨149, true, (154887/500000)⟩, ⟨479, true, (61887/500000)⟩, ⟨469, true, (125579/1000000)⟩, ⟨246, true, (101887/1000000)⟩, ⟨69, false, (307903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨149, false, (12848899583/25000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (29931187479/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 24, 26, 28, 34, 35, 45, 57, 58, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 43, [4], ⟨134, false, (32927/50000)⟩⟩, ⟨.polynomial 43, [8], ⟨145, false, (55409/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [39, 56, 62, 30, 65, 59, 19], ⟨368, true, (48811/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 29, 62, 12, 73, 25, 68], ⟨17, true, (63279/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [28, 54, 16, 19, 4, 26, 0], ⟨16, true, (28157/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [28, 19, 17, 60, 62, 58, 25], ⟨468, true, (65551/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [4, 55, 57, 16, 36, 5], ⟨347, false, (244419/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [5, 56, 58, 17, 65, 42], ⟨357, false, (545029/1000000)⟩⟩]
def state30 : List Endpoint := [⟨357, false, (545029/1000000)⟩, ⟨347, false, (244419/500000)⟩, ⟨468, true, (65551/500000)⟩, ⟨16, true, (28157/125000)⟩, ⟨17, true, (63279/500000)⟩, ⟨368, true, (48811/500000)⟩, ⟨145, false, (55409/100000)⟩, ⟨134, false, (32927/50000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [6, 57, 59, 18, 15, 64], ⟨137, true, (7653/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [7, 58, 60, 19, 62, 41], ⟨578, false, (525533/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [8, 59, 61, 20, 13, 58], ⟨178, true, (18471/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [43, 27, 24, 13, 32, 30, 74], ⟨236, true, (84073/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [2, 56, 25, 26, 68, 3, 30], ⟨136, true, (239973/1000000)⟩⟩, ⟨.polynomial 0, [81, 8, 65], ⟨14, true, (51407/125000)⟩⟩, ⟨.polynomial 45, [80, 10, 63], ⟨15, true, (156279/500000)⟩⟩, ⟨.polynomial 47, [3, 75, 70], ⟨235, true, (177073/500000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (177073/500000)⟩, ⟨15, true, (156279/500000)⟩, ⟨14, true, (51407/125000)⟩, ⟨136, true, (239973/1000000)⟩, ⟨236, true, (84073/500000)⟩, ⟨178, true, (18471/100000)⟩, ⟨578, false, (525533/1000000)⟩, ⟨137, true, (7653/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 50, [68, 10, 32], ⟨148, true, (81323/200000)⟩⟩, ⟨.polynomial 52, [67, 11, 61], ⟨478, true, (158551/500000)⟩⟩, ⟨.polynomial 53, [12, 45, 60], ⟨489, true, (349681/1000000)⟩⟩, ⟨.polynomial 55, [8, 64, 60], ⟨189, true, (37071/100000)⟩⟩, ⟨.polynomial 3, [92, 76, 20, 4, 60], ⟨123, true, (204359/1000000)⟩⟩, ⟨.polynomial 4, [0, 38, 84, 77, 59], ⟨138, true, (122877/1000000)⟩⟩, ⟨.polynomial 5, [80, 0, 79, 78, 21], ⟨358, true, (62377/500000)⟩⟩, ⟨.polynomial 65, [75, 28, 69, 81, 48, 78, 58], ⟨469, true, (31459/250000)⟩⟩]
def state32 : List Endpoint := [⟨469, true, (31459/250000)⟩, ⟨358, true, (62377/500000)⟩, ⟨138, true, (122877/1000000)⟩, ⟨123, true, (204359/1000000)⟩, ⟨189, true, (37071/100000)⟩, ⟨489, true, (349681/1000000)⟩, ⟨478, true, (158551/500000)⟩, ⟨148, true, (81323/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 17, [66, 80, 4, 79, 70, 1, 58], ⟨168, true, (22853/125000)⟩⟩, ⟨.polynomial 57, [29, 22, 8, 80, 78, 12, 57], ⟨346, true, (114741/1000000)⟩⟩, ⟨.polynomial 19, [69, 88, 85, 78, 34, 77, 59], ⟨267, true, (41859/250000)⟩⟩, ⟨.polynomial 62, [82, 78, 39, 31, 33, 79, 26], ⟨567, true, (115301/1000000)⟩⟩, ⟨.polynomial 63, [83, 11, 25, 32, 5, 80, 27], ⟨568, true, (62829/500000)⟩⟩, ⟨.polynomial 58, [84, 54, 40, 33, 34, 81, 28], ⟨569, true, (179981/1000000)⟩⟩, ⟨.polynomial 66, [99, 77, 16, 42, 30, 80, 29], ⟨67, true, (77323/500000)⟩⟩, ⟨.polynomial 21, [87, 75, 9, 3, 8, 78, 63], ⟨367, true, (27717/250000)⟩⟩]
def state33 : List Endpoint := [⟨367, true, (27717/250000)⟩, ⟨67, true, (77323/500000)⟩, ⟨569, true, (179981/1000000)⟩, ⟨568, true, (62829/500000)⟩, ⟨567, true, (115301/1000000)⟩, ⟨267, true, (41859/250000)⟩, ⟨346, true, (114741/1000000)⟩, ⟨168, true, (22853/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨367, true, (27717/250000)⟩, ⟨67, true, (77323/500000)⟩, ⟨569, true, (179981/1000000)⟩, ⟨568, true, (62829/500000)⟩, ⟨567, true, (115301/1000000)⟩, ⟨267, true, (41859/250000)⟩, ⟨346, true, (114741/1000000)⟩, ⟨168, true, (22853/125000)⟩, ⟨469, true, (31459/250000)⟩, ⟨358, true, (62377/500000)⟩, ⟨138, true, (122877/1000000)⟩, ⟨123, true, (204359/1000000)⟩, ⟨489, true, (349681/1000000)⟩, ⟨478, true, (158551/500000)⟩, ⟨235, true, (177073/500000)⟩, ⟨15, true, (156279/500000)⟩, ⟨14, true, (51407/125000)⟩, ⟨136, true, (239973/1000000)⟩, ⟨357, false, (545029/1000000)⟩, ⟨347, false, (244419/500000)⟩, ⟨468, true, (65551/500000)⟩, ⟨589, true, (395567/1000000)⟩, ⟨145, true, (17073/50000)⟩, ⟨246, true, (101887/1000000)⟩, ⟨69, false, (307903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨149, false, (12848899583/25000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (29931187479/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 24, 25, 26, 33, 36, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 22, [51, 37, 10, 2, 9, 41, 27], ⟨369, true, (149111/1000000)⟩⟩, ⟨.polynomial 25, [23, 37, 45, 13, 47, 22, 27], ⟨457, true, (156559/1000000)⟩⟩, ⟨.polynomial 31, [3, 61, 40], ⟨69, true, (170323/500000)⟩⟩, ⟨.polynomial 33, [26, 8, 48], ⟨247, true, (362323/1000000)⟩⟩, ⟨.polynomial 34, [9, 58, 42], ⟨269, true, (88359/250000)⟩⟩, ⟨.polynomial 64, [11, 22, 52], ⟨134, true, (223857/500000)⟩⟩, ⟨.polynomial 60, [56, 6, 10], ⟨357, true, (319169/1000000)⟩⟩, ⟨.polynomial 61, [57, 6, 9], ⟨359, true, (105523/250000)⟩⟩]
def state34 : List Endpoint := [⟨359, true, (105523/250000)⟩, ⟨357, true, (319169/1000000)⟩, ⟨134, true, (223857/500000)⟩, ⟨269, true, (88359/250000)⟩, ⟨247, true, (362323/1000000)⟩, ⟨69, true, (170323/500000)⟩, ⟨457, true, (156559/1000000)⟩, ⟨369, true, (149111/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 36, [6, 54, 52], ⟨145, true, (342559/1000000)⟩⟩, ⟨.polynomial 37, [56, 29, 16], ⟨148, true, (203463/500000)⟩⟩, ⟨.polynomial 39, [54, 14, 52], ⟨156, true, (301301/1000000)⟩⟩, ⟨.polynomial 40, [14, 13, 48], ⟨589, true, (398639/1000000)⟩⟩, ⟨.polynomial 42, [27], ⟨13, true, (156279/500000)⟩⟩, ⟨.polynomial 43, [4], ⟨134, false, (657441/1000000)⟩⟩, ⟨.polynomial 43, [8], ⟨145, false, (276143/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [49, 23, 12, 78, 81, 71], ⟨246, true, (50969/500000)⟩⟩]
def state35 : List Endpoint := [⟨246, true, (50969/500000)⟩, ⟨145, false, (276143/500000)⟩, ⟨134, false, (657441/1000000)⟩, ⟨13, true, (156279/500000)⟩, ⟨589, true, (398639/1000000)⟩, ⟨156, true, (301301/1000000)⟩, ⟨148, true, (203463/500000)⟩, ⟨145, true, (342559/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [40, 54, 75, 17, 78, 24], ⟨479, true, (30953/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [49, 66, 72, 1, 75, 69, 26], ⟨368, true, (97691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [49, 1, 72, 14, 83, 34, 78], ⟨17, true, (126813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [38, 64, 19, 25, 6, 35, 0], ⟨16, true, (226661/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [38, 24, 20, 70, 72, 68, 33], ⟨468, true, (131239/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [6, 65, 67, 19, 46, 7], ⟨347, false, (97511/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [7, 66, 68, 20, 75, 52], ⟨357, false, (544011/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [8, 67, 69, 21, 17, 74], ⟨137, true, (96127/500000)⟩⟩]
def state36 : List Endpoint := [⟨137, true, (96127/500000)⟩, ⟨357, false, (544011/1000000)⟩, ⟨347, false, (97511/200000)⟩, ⟨468, true, (131239/1000000)⟩, ⟨16, true, (226661/1000000)⟩, ⟨17, true, (126813/1000000)⟩, ⟨368, true, (97691/1000000)⟩, ⟨479, true, (30953/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [9, 68, 70, 22, 72, 51], ⟨578, false, (131147/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [10, 69, 71, 23, 15, 68], ⟨178, true, (92693/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [53, 33, 29, 15, 40, 37, 84], ⟨236, true, (168789/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [2, 66, 30, 31, 78, 3, 37], ⟨136, true, (48149/200000)⟩⟩, ⟨.polynomial 0, [91, 8, 75], ⟨14, true, (412661/1000000)⟩⟩, ⟨.polynomial 45, [90, 10, 73], ⟨15, true, (312813/1000000)⟩⟩, ⟨.polynomial 47, [3, 85, 80], ⟨235, true, (354789/1000000)⟩⟩, ⟨.polynomial 50, [78, 10, 38], ⟨148, true, (407063/1000000)⟩⟩]
def state37 : List Endpoint := [⟨148, true, (407063/1000000)⟩, ⟨235, true, (354789/1000000)⟩, ⟨15, true, (312813/1000000)⟩, ⟨14, true, (412661/1000000)⟩, ⟨136, true, (48149/200000)⟩, ⟨236, true, (168789/1000000)⟩, ⟨178, true, (92693/500000)⟩, ⟨578, false, (131147/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨148, true, (407063/1000000)⟩, ⟨235, true, (354789/1000000)⟩, ⟨15, true, (312813/1000000)⟩, ⟨14, true, (412661/1000000)⟩, ⟨136, true, (48149/200000)⟩, ⟨178, true, (92693/500000)⟩, ⟨357, false, (544011/1000000)⟩, ⟨347, false, (97511/200000)⟩, ⟨468, true, (131239/1000000)⟩, ⟨368, true, (97691/1000000)⟩, ⟨479, true, (30953/250000)⟩, ⟨246, true, (50969/500000)⟩, ⟨134, false, (657441/1000000)⟩, ⟨13, true, (156279/500000)⟩, ⟨589, true, (398639/1000000)⟩, ⟨145, true, (342559/1000000)⟩, ⟨359, true, (105523/250000)⟩, ⟨357, true, (319169/1000000)⟩, ⟨269, true, (88359/250000)⟩, ⟨369, true, (149111/1000000)⟩, ⟨367, true, (27717/250000)⟩, ⟨469, true, (31459/250000)⟩, ⟨358, true, (62377/500000)⟩, ⟨69, false, (307903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨149, false, (12848899583/25000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (29931187479/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 9, 10, 11, 14, 15, 16, 18, 19, 20, 23, 24, 25, 27, 31, 32, 40, 41, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [45, 10, 39], ⟨149, true, (77453/250000)⟩⟩, ⟨.polynomial 52, [45, 9, 39], ⟨478, true, (317239/1000000)⟩⟩, ⟨.polynomial 53, [10, 23, 38], ⟨489, true, (14003/40000)⟩⟩, ⟨.polynomial 55, [8, 42, 38], ⟨189, true, (185693/500000)⟩⟩, ⟨.polynomial 3, [70, 54, 17, 5, 38], ⟨123, true, (204789/1000000)⟩⟩, ⟨.polynomial 4, [0, 27, 62, 55, 37], ⟨138, true, (30769/250000)⟩⟩, ⟨.polynomial 5, [58, 0, 57, 56, 18], ⟨358, true, (62503/500000)⟩⟩, ⟨.polynomial 65, [53, 23, 47, 59, 6, 56, 36], ⟨469, true, (63071/500000)⟩⟩]
def state38 : List Endpoint := [⟨469, true, (63071/500000)⟩, ⟨358, true, (62503/500000)⟩, ⟨138, true, (30769/250000)⟩, ⟨123, true, (204789/1000000)⟩, ⟨189, true, (185693/500000)⟩, ⟨489, true, (14003/40000)⟩, ⟨478, true, (317239/1000000)⟩, ⟨149, true, (77453/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 17, [44, 58, 4, 57, 48, 1, 36], ⟨168, true, (91503/500000)⟩⟩, ⟨.polynomial 57, [24, 18, 9, 58, 56, 13, 35], ⟨346, true, (115041/1000000)⟩⟩, ⟨.polynomial 19, [47, 66, 63, 56, 28, 55, 37], ⟨267, true, (83719/500000)⟩⟩, ⟨.polynomial 62, [60, 56, 31, 26, 28, 57, 23], ⟨567, true, (14509/125000)⟩⟩, ⟨.polynomial 63, [61, 12, 21, 27, 5, 58, 24], ⟨568, true, (63083/500000)⟩⟩, ⟨.polynomial 58, [62, 12, 32, 28, 29, 59, 25], ⟨569, true, (181227/1000000)⟩⟩, ⟨.polynomial 66, [77, 55, 17, 34, 27, 58, 26], ⟨67, true, (777/5000)⟩⟩, ⟨.polynomial 21, [65, 53, 9, 3, 8, 56, 41], ⟨367, true, (111041/1000000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (111041/1000000)⟩, ⟨67, true, (777/5000)⟩, ⟨569, true, (181227/1000000)⟩, ⟨568, true, (63083/500000)⟩, ⟨567, true, (14509/125000)⟩, ⟨267, true, (83719/500000)⟩, ⟨346, true, (115041/1000000)⟩, ⟨168, true, (91503/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 22, [66, 52, 10, 2, 9, 56, 42], ⟨369, true, (149429/1000000)⟩⟩, ⟨.polynomial 25, [32, 52, 60, 14, 62, 31, 42], ⟨457, true, (157217/1000000)⟩⟩, ⟨.polynomial 31, [3, 76, 55], ⟨69, true, (1707/5000)⟩⟩, ⟨.polynomial 33, [30, 8, 63], ⟨247, true, (45297/125000)⟩⟩, ⟨.polynomial 34, [9, 73, 57], ⟨269, true, (176719/500000)⟩⟩, ⟨.polynomial 64, [11, 25, 67], ⟨134, true, (224393/500000)⟩⟩, ⟨.polynomial 60, [71, 6, 10], ⟨357, true, (320113/1000000)⟩⟩, ⟨.polynomial 61, [72, 6, 9], ⟨359, true, (52957/125000)⟩⟩]
def state40 : List Endpoint := [⟨359, true, (52957/125000)⟩, ⟨357, true, (320113/1000000)⟩, ⟨134, true, (224393/500000)⟩, ⟨269, true, (176719/500000)⟩, ⟨247, true, (45297/125000)⟩, ⟨69, true, (1707/5000)⟩, ⟨457, true, (157217/1000000)⟩, ⟨369, true, (149429/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 36, [6, 69, 67], ⟨145, true, (343217/1000000)⟩⟩, ⟨.polynomial 37, [71, 33, 16], ⟨148, true, (81449/200000)⟩⟩, ⟨.polynomial 39, [69, 14, 67], ⟨156, true, (37759/125000)⟩⟩, ⟨.polynomial 40, [14, 13, 63], ⟨589, true, (400393/1000000)⟩⟩, ⟨.polynomial 42, [30], ⟨13, true, (312813/1000000)⟩⟩, ⟨.polynomial 43, [4], ⟨134, false, (656783/1000000)⟩⟩, ⟨.polynomial 43, [8], ⟨145, false, (275607/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [64, 23, 12, 93, 96, 86], ⟨246, true, (50999/500000)⟩⟩]
def state41 : List Endpoint := [⟨246, true, (50999/500000)⟩, ⟨145, false, (275607/500000)⟩, ⟨134, false, (656783/1000000)⟩, ⟨13, true, (312813/1000000)⟩, ⟨589, true, (400393/1000000)⟩, ⟨156, true, (37759/125000)⟩, ⟨148, true, (81449/200000)⟩, ⟨145, true, (343217/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [55, 69, 90, 17, 93, 24], ⟨479, true, (123859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [64, 81, 87, 1, 90, 84, 26], ⟨368, true, (97731/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 1, 87, 14, 98, 37, 93], ⟨17, true, (63481/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [42, 79, 19, 25, 6, 38, 0], ⟨16, true, (5687/25000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [42, 24, 20, 85, 87, 83, 34], ⟨468, true, (65667/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [6, 80, 82, 19, 61, 7], ⟨347, false, (121697/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [7, 81, 83, 20, 90, 67], ⟨357, false, (543403/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [8, 82, 84, 21, 17, 89], ⟨137, true, (192809/1000000)⟩⟩]
def state42 : List Endpoint := [⟨137, true, (192809/1000000)⟩, ⟨357, false, (543403/1000000)⟩, ⟨347, false, (121697/250000)⟩, ⟨468, true, (65667/500000)⟩, ⟨16, true, (5687/25000)⟩, ⟨17, true, (63481/500000)⟩, ⟨368, true, (97731/1000000)⟩, ⟨479, true, (123859/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨137, true, (192809/1000000)⟩, ⟨357, false, (543403/1000000)⟩, ⟨347, false, (121697/250000)⟩, ⟨468, true, (65667/500000)⟩, ⟨16, true, (5687/25000)⟩, ⟨17, true, (63481/500000)⟩, ⟨368, true, (97731/1000000)⟩, ⟨479, true, (123859/1000000)⟩, ⟨246, true, (50999/500000)⟩, ⟨145, false, (275607/500000)⟩, ⟨134, false, (656783/1000000)⟩, ⟨13, true, (312813/1000000)⟩, ⟨589, true, (400393/1000000)⟩, ⟨156, true, (37759/125000)⟩, ⟨148, true, (81449/200000)⟩, ⟨145, true, (343217/1000000)⟩, ⟨359, true, (52957/125000)⟩, ⟨357, true, (320113/1000000)⟩, ⟨269, true, (176719/500000)⟩, ⟨457, true, (157217/1000000)⟩, ⟨369, true, (149429/1000000)⟩, ⟨367, true, (111041/1000000)⟩, ⟨568, true, (63083/500000)⟩, ⟨567, true, (14509/125000)⟩, ⟨168, true, (91503/500000)⟩, ⟨469, true, (63071/500000)⟩, ⟨358, true, (62503/500000)⟩, ⟨138, true, (30769/250000)⟩, ⟨123, true, (204789/1000000)⟩, ⟨235, true, (354789/1000000)⟩, ⟨69, false, (307903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨149, false, (12848899583/25000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (29931187479/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 27, 28, 31, 32, 33, 34, 35, 41, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [9, 50, 52, 19, 54, 33], ⟨578, false, (65503/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [10, 51, 53, 20, 15, 50], ⟨178, true, (929/5000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [35, 26, 24, 15, 31, 30, 66], ⟨236, true, (21141/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [2, 48, 25, 26, 60, 3, 30], ⟨136, true, (60297/250000)⟩⟩, ⟨.polynomial 0, [73, 8, 57], ⟨14, true, (10337/25000)⟩⟩, ⟨.polynomial 45, [72, 10, 55], ⟨15, true, (156481/500000)⟩⟩, ⟨.polynomial 47, [3, 67, 62], ⟨235, true, (44391/125000)⟩⟩, ⟨.polynomial 50, [60, 10, 31], ⟨148, true, (20367/50000)⟩⟩]
def state43 : List Endpoint := [⟨148, true, (20367/50000)⟩, ⟨235, true, (44391/125000)⟩, ⟨15, true, (156481/500000)⟩, ⟨14, true, (10337/25000)⟩, ⟨136, true, (60297/250000)⟩, ⟨236, true, (21141/125000)⟩, ⟨178, true, (929/5000)⟩, ⟨578, false, (65503/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 51, [60, 15, 54], ⟨149, true, (309859/1000000)⟩⟩, ⟨.polynomial 52, [60, 12, 54], ⟨478, true, (158667/500000)⟩⟩, ⟨.polynomial 53, [13, 35, 53], ⟨489, true, (87619/250000)⟩⟩, ⟨.polynomial 55, [9, 57, 53], ⟨189, true, (1859/5000)⟩⟩, ⟨.polynomial 3, [85, 69, 23, 5, 53], ⟨123, true, (205019/1000000)⟩⟩, ⟨.polynomial 4, [0, 39, 77, 70, 52], ⟨138, true, (61593/500000)⟩⟩, ⟨.polynomial 5, [73, 0, 72, 71, 24], ⟨358, true, (25031/200000)⟩⟩, ⟨.polynomial 65, [68, 31, 62, 74, 6, 71, 51], ⟨469, true, (126317/1000000)⟩⟩]
def state44 : List Endpoint := [⟨469, true, (126317/1000000)⟩, ⟨358, true, (25031/200000)⟩, ⟨138, true, (61593/500000)⟩, ⟨123, true, (205019/1000000)⟩, ⟨189, true, (1859/5000)⟩, ⟨489, true, (87619/250000)⟩, ⟨478, true, (158667/500000)⟩, ⟨149, true, (309859/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 17, [59, 73, 4, 72, 63, 1, 51], ⟨168, true, (36623/200000)⟩⟩, ⟨.polynomial 57, [32, 23, 9, 73, 71, 13, 50], ⟨346, true, (115219/1000000)⟩⟩, ⟨.polynomial 19, [62, 81, 78, 71, 36, 70, 52], ⟨267, true, (167439/1000000)⟩⟩, ⟨.polynomial 62, [75, 71, 40, 34, 36, 72, 29], ⟨567, true, (116523/1000000)⟩⟩, ⟨.polynomial 63, [76, 12, 26, 35, 5, 73, 30], ⟨568, true, (15809/125000)⟩⟩, ⟨.polynomial 58, [77, 12, 41, 36, 37, 74, 31], ⟨569, true, (2843/15625)⟩⟩, ⟨.polynomial 66, [92, 70, 17, 43, 33, 73, 32], ⟨67, true, (155839/1000000)⟩⟩, ⟨.polynomial 21, [80, 68, 9, 3, 8, 71, 56], ⟨367, true, (55571/500000)⟩⟩]
def state45 : List Endpoint := [⟨367, true, (55571/500000)⟩, ⟨67, true, (155839/1000000)⟩, ⟨569, true, (2843/15625)⟩, ⟨568, true, (15809/125000)⟩, ⟨567, true, (116523/1000000)⟩, ⟨267, true, (167439/1000000)⟩, ⟨346, true, (115219/1000000)⟩, ⟨168, true, (36623/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨367, true, (55571/500000)⟩, ⟨67, true, (155839/1000000)⟩, ⟨569, true, (2843/15625)⟩, ⟨568, true, (15809/125000)⟩, ⟨567, true, (116523/1000000)⟩, ⟨267, true, (167439/1000000)⟩, ⟨346, true, (115219/1000000)⟩, ⟨168, true, (36623/200000)⟩, ⟨469, true, (126317/1000000)⟩, ⟨358, true, (25031/200000)⟩, ⟨138, true, (61593/500000)⟩, ⟨123, true, (205019/1000000)⟩, ⟨489, true, (87619/250000)⟩, ⟨478, true, (158667/500000)⟩, ⟨235, true, (44391/125000)⟩, ⟨15, true, (156481/500000)⟩, ⟨14, true, (10337/25000)⟩, ⟨136, true, (60297/250000)⟩, ⟨357, false, (543403/1000000)⟩, ⟨347, false, (121697/250000)⟩, ⟨468, true, (65667/500000)⟩, ⟨246, true, (50999/500000)⟩, ⟨589, true, (400393/1000000)⟩, ⟨145, true, (343217/1000000)⟩, ⟨69, false, (307903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 25, 26, 27, 32, 36, 39, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 22, [50, 36, 10, 2, 9, 40, 27], ⟨369, true, (74807/500000)⟩⟩, ⟨.polynomial 25, [24, 36, 44, 13, 46, 23, 27], ⟨457, true, (78811/500000)⟩⟩, ⟨.polynomial 31, [3, 59, 39], ⟨69, true, (341839/1000000)⟩⟩, ⟨.polynomial 33, [24, 8, 47], ⟨247, true, (362437/1000000)⟩⟩, ⟨.polynomial 34, [9, 57, 41], ⟨269, true, (353439/1000000)⟩⟩, ⟨.polynomial 64, [11, 22, 51], ⟨134, true, (449407/1000000)⟩⟩, ⟨.polynomial 60, [55, 6, 10], ⟨357, true, (64133/200000)⟩⟩, ⟨.polynomial 61, [56, 6, 9], ⟨359, true, (212283/500000)⟩⟩]
def state46 : List Endpoint := [⟨359, true, (212283/500000)⟩, ⟨357, true, (64133/200000)⟩, ⟨134, true, (449407/1000000)⟩, ⟨269, true, (353439/1000000)⟩, ⟨247, true, (362437/1000000)⟩, ⟨69, true, (341839/1000000)⟩, ⟨457, true, (78811/500000)⟩, ⟨369, true, (74807/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 36, [6, 53, 51], ⟨145, true, (171811/500000)⟩⟩, ⟨.polynomial 37, [55, 29, 16], ⟨148, true, (407449/1000000)⟩⟩, ⟨.polynomial 39, [53, 14, 51], ⟨156, true, (302523/1000000)⟩⟩, ⟨.polynomial 40, [14, 13, 47], ⟨589, true, (25089/62500)⟩⟩, ⟨.polynomial 42, [27], ⟨13, true, (156481/500000)⟩⟩, ⟨.polynomial 43, [4], ⟨134, false, (328189/500000)⟩⟩, ⟨.polynomial 43, [8], ⟨145, false, (550593/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [48, 23, 12, 76, 79, 70], ⟨246, true, (6377/62500)⟩⟩]
def state47 : List Endpoint := [⟨246, true, (6377/62500)⟩, ⟨145, false, (550593/1000000)⟩, ⟨134, false, (328189/500000)⟩, ⟨13, true, (156481/500000)⟩, ⟨589, true, (25089/62500)⟩, ⟨156, true, (302523/1000000)⟩, ⟨148, true, (407449/1000000)⟩, ⟨145, true, (171811/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [40, 53, 73, 17, 76, 24], ⟨479, true, (24777/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [48, 65, 71, 1, 73, 68, 26], ⟨368, true, (48877/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [48, 1, 71, 14, 81, 34, 76], ⟨17, true, (127049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [38, 63, 19, 25, 6, 35, 0], ⟨16, true, (56991/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [38, 24, 20, 69, 71, 67, 33], ⟨468, true, (131393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [6, 64, 66, 19, 46, 7], ⟨347, false, (486329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [7, 65, 67, 20, 74, 51], ⟨357, false, (10861/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [8, 66, 68, 21, 17, 73], ⟨137, true, (193131/1000000)⟩⟩]
def state48 : List Endpoint := [⟨137, true, (193131/1000000)⟩, ⟨357, false, (10861/20000)⟩, ⟨347, false, (486329/1000000)⟩, ⟨468, true, (131393/1000000)⟩, ⟨16, true, (56991/250000)⟩, ⟨17, true, (127049/1000000)⟩, ⟨368, true, (48877/500000)⟩, ⟨479, true, (24777/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [9, 67, 69, 22, 71, 51], ⟨578, false, (523697/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [10, 68, 70, 23, 15, 67], ⟨178, true, (46511/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [53, 33, 29, 15, 40, 37, 82], ⟨236, true, (169317/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [2, 65, 30, 31, 77, 3, 37], ⟨136, true, (60361/250000)⟩⟩, ⟨.polynomial 0, [89, 8, 74], ⟨14, true, (103491/250000)⟩⟩, ⟨.polynomial 45, [88, 10, 72], ⟨15, true, (313049/1000000)⟩⟩, ⟨.polynomial 47, [3, 84, 79], ⟨235, true, (355317/1000000)⟩⟩, ⟨.polynomial 67, [15, 36, 75], ⟨247, true, (362471/1000000)⟩⟩]
def state49 : List Endpoint := [⟨247, true, (362471/1000000)⟩, ⟨235, true, (355317/1000000)⟩, ⟨15, true, (313049/1000000)⟩, ⟨14, true, (103491/250000)⟩, ⟨136, true, (60361/250000)⟩, ⟨236, true, (169317/1000000)⟩, ⟨178, true, (46511/250000)⟩, ⟨578, false, (523697/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨247, true, (362471/1000000)⟩, ⟨235, true, (355317/1000000)⟩, ⟨15, true, (313049/1000000)⟩, ⟨14, true, (103491/250000)⟩, ⟨136, true, (60361/250000)⟩, ⟨178, true, (46511/250000)⟩, ⟨357, false, (10861/20000)⟩, ⟨347, false, (486329/1000000)⟩, ⟨468, true, (131393/1000000)⟩, ⟨368, true, (48877/500000)⟩, ⟨479, true, (24777/200000)⟩, ⟨134, false, (328189/500000)⟩, ⟨13, true, (156481/500000)⟩, ⟨589, true, (25089/62500)⟩, ⟨145, true, (171811/500000)⟩, ⟨359, true, (212283/500000)⟩, ⟨357, true, (64133/200000)⟩, ⟨269, true, (353439/1000000)⟩, ⟨369, true, (74807/500000)⟩, ⟨367, true, (55571/500000)⟩, ⟨168, true, (36623/200000)⟩, ⟨469, true, (126317/1000000)⟩, ⟨358, true, (25031/200000)⟩, ⟨69, false, (307903/500000)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨135, false, (171331/200000)⟩, ⟨249, false, (875329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (45749/62500)⟩, ⟨49, false, (208954881223/250000000000)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (73515640791/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41045118777/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 6, 9, 10, 11, 14, 15, 18, 19, 20, 23, 24, 25, 27, 31, 32, 39, 40, 41, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [44, 8, 20], ⟨148, true, (101877/250000)⟩⟩, ⟨.polynomial 51, [44, 11, 38], ⟨149, true, (61977/200000)⟩⟩, ⟨.polynomial 52, [44, 10, 38], ⟨478, true, (317393/1000000)⟩⟩, ⟨.polynomial 53, [11, 24, 37], ⟨489, true, (35071/100000)⟩⟩, ⟨.polynomial 55, [9, 41, 37], ⟨189, true, (93011/250000)⟩⟩, ⟨.polynomial 3, [67, 53, 17, 6, 37], ⟨123, true, (205149/1000000)⟩⟩, ⟨.polynomial 4, [0, 28, 60, 54, 36], ⟨138, true, (493/4000)⟩⟩, ⟨.polynomial 5, [57, 0, 56, 55, 18], ⟨358, true, (62623/500000)⟩⟩]
def state50 : List Endpoint := [⟨358, true, (62623/500000)⟩, ⟨138, true, (493/4000)⟩, ⟨123, true, (205149/1000000)⟩, ⟨189, true, (93011/250000)⟩, ⟨489, true, (35071/100000)⟩, ⟨478, true, (317393/1000000)⟩, ⟨149, true, (61977/200000)⟩, ⟨148, true, (101877/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 65, [52, 23, 46, 58, 6, 55, 35], ⟨469, true, (63209/500000)⟩⟩, ⟨.polynomial 17, [43, 57, 4, 56, 47, 1, 35], ⟨168, true, (183181/1000000)⟩⟩, ⟨.polynomial 57, [24, 19, 9, 57, 55, 14, 35], ⟨346, true, (4613/40000)⟩⟩, ⟨.polynomial 62, [58, 54, 30, 25, 27, 55, 22], ⟨567, true, (23359/200000)⟩⟩, ⟨.polynomial 63, [59, 11, 21, 26, 4, 56, 23], ⟨568, true, (126659/1000000)⟩⟩, ⟨.polynomial 58, [60, 11, 31, 27, 28, 57, 24], ⟨569, true, (91193/500000)⟩⟩, ⟨.polynomial 66, [73, 53, 17, 33, 26, 56, 25], ⟨67, true, (78051/500000)⟩⟩, ⟨.polynomial 21, [63, 51, 8, 3, 7, 54, 40], ⟨367, true, (111203/1000000)⟩⟩]
def state51 : List Endpoint := [⟨367, true, (111203/1000000)⟩, ⟨67, true, (78051/500000)⟩, ⟨569, true, (91193/500000)⟩, ⟨568, true, (126659/1000000)⟩, ⟨567, true, (23359/200000)⟩, ⟨346, true, (4613/40000)⟩, ⟨168, true, (183181/1000000)⟩, ⟨469, true, (63209/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 22, [64, 50, 9, 2, 8, 54, 41], ⟨369, true, (5989/40000)⟩⟩, ⟨.polynomial 25, [31, 50, 58, 13, 60, 30, 41], ⟨457, true, (157863/1000000)⟩⟩, ⟨.polynomial 31, [3, 73, 53], ⟨69, true, (171051/500000)⟩⟩, ⟨.polynomial 64, [8, 23, 63], ⟨134, true, (449769/1000000)⟩⟩, ⟨.polynomial 60, [67, 4, 8], ⟨357, true, (160499/500000)⟩⟩, ⟨.polynomial 61, [68, 4, 7], ⟨359, true, (425111/1000000)⟩⟩, ⟨.polynomial 36, [4, 65, 63], ⟨145, true, (343863/1000000)⟩⟩, ⟨.polynomial 37, [67, 31, 13], ⟨148, true, (203787/500000)⟩⟩]
def state52 : List Endpoint := [⟨148, true, (203787/500000)⟩, ⟨145, true, (343863/1000000)⟩, ⟨359, true, (425111/1000000)⟩, ⟨357, true, (160499/500000)⟩, ⟨134, true, (449769/1000000)⟩, ⟨69, true, (171051/500000)⟩, ⟨457, true, (157863/1000000)⟩, ⟨369, true, (5989/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 39, [65, 12, 63], ⟨156, true, (60559/200000)⟩⟩, ⟨.polynomial 40, [12, 11, 59], ⟨589, true, (80409/200000)⟩⟩, ⟨.polynomial 42, [28], ⟨13, true, (313049/1000000)⟩⟩, ⟨.polynomial 43, [4], ⟨134, false, (656137/1000000)⟩⟩, ⟨.polynomial 43, [8], ⟨145, false, (550231/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [60, 20, 10, 87, 90, 82], ⟨246, true, (25513/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [53, 65, 85, 15, 87, 21], ⟨479, true, (1239/10000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [60, 77, 83, 1, 85, 80, 23], ⟨368, true, (97769/1000000)⟩⟩]
def state53 : List Endpoint := [⟨368, true, (97769/1000000)⟩, ⟨479, true, (1239/10000)⟩, ⟨246, true, (25513/250000)⟩, ⟨145, false, (550231/1000000)⟩, ⟨134, false, (656137/1000000)⟩, ⟨13, true, (313049/1000000)⟩, ⟨589, true, (80409/200000)⟩, ⟨156, true, (60559/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨368, true, (97769/1000000)⟩, ⟨479, true, (1239/10000)⟩, ⟨145, false, (550231/1000000)⟩, ⟨134, false, (656137/1000000)⟩, ⟨13, true, (313049/1000000)⟩, ⟨589, true, (80409/200000)⟩, ⟨156, true, (60559/200000)⟩, ⟨148, true, (203787/500000)⟩, ⟨145, true, (343863/1000000)⟩, ⟨359, true, (425111/1000000)⟩, ⟨357, true, (160499/500000)⟩, ⟨457, true, (157863/1000000)⟩, ⟨369, true, (5989/40000)⟩, ⟨367, true, (111203/1000000)⟩, ⟨568, true, (126659/1000000)⟩, ⟨567, true, (23359/200000)⟩, ⟨346, true, (4613/40000)⟩, ⟨168, true, (183181/1000000)⟩, ⟨469, true, (63209/500000)⟩, ⟨358, true, (62623/500000)⟩, ⟨123, true, (205149/1000000)⟩, ⟨478, true, (317393/1000000)⟩, ⟨247, true, (362471/1000000)⟩, ⟨235, true, (355317/1000000)⟩, ⟨14, true, (103491/250000)⟩, ⟨357, false, (10861/20000)⟩, ⟨347, false, (486329/1000000)⟩, ⟨269, true, (353439/1000000)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨359, false, (45749/62500)⟩, ⟨249, false, (875329/1000000)⟩, ⟨235, false, (45749/62500)⟩, ⟨35, false, (171331/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28669/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26, 29, 32, 33, 35, 38, 39, 49, 56, 57, 58, 60, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 92, 94] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [31, 1, 50, 22, 56, 24, 53], ⟨17, true, (127101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [27, 43, 14, 17, 5, 25, 0], ⟨16, true, (228253/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [27, 17, 15, 48, 50, 47, 23], ⟨468, true, (32857/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [5, 44, 46, 14, 10, 43], ⟨178, true, (186187/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [33, 21, 18, 10, 27, 24, 56], ⟨236, true, (84713/500000)⟩⟩, ⟨.polynomial 0, [60, 3, 49], ⟨14, true, (414253/1000000)⟩⟩, ⟨.polynomial 47, [1, 57, 52], ⟨235, true, (177713/500000)⟩⟩, ⟨.polynomial 50, [51, 4, 24], ⟨148, true, (407609/1000000)⟩⟩]
def state54 : List Endpoint := [⟨148, true, (407609/1000000)⟩, ⟨235, true, (177713/500000)⟩, ⟨14, true, (414253/1000000)⟩, ⟨236, true, (84713/500000)⟩, ⟨178, true, (186187/1000000)⟩, ⟨468, true, (32857/250000)⟩, ⟨16, true, (228253/1000000)⟩, ⟨17, true, (127101/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 51, [51, 9, 45], ⟨149, true, (3099/10000)⟩⟩, ⟨.polynomial 52, [51, 6, 45], ⟨478, true, (79357/250000)⟩⟩, ⟨.polynomial 53, [7, 28, 45], ⟨489, true, (175423/500000)⟩⟩, ⟨.polynomial 55, [7, 48, 45], ⟨189, true, (372187/1000000)⟩⟩, ⟨.polynomial 3, [69, 59, 16, 5, 45], ⟨123, true, (8209/40000)⟩⟩, ⟨.polynomial 4, [0, 32, 65, 60, 45], ⟨138, true, (123289/1000000)⟩⟩, ⟨.polynomial 5, [63, 0, 62, 61, 17], ⟨358, true, (125301/1000000)⟩⟩, ⟨.polynomial 17, [50, 62, 3, 61, 53, 0, 45], ⟨168, true, (9161/50000)⟩⟩]
def state55 : List Endpoint := [⟨168, true, (9161/50000)⟩, ⟨358, true, (125301/1000000)⟩, ⟨138, true, (123289/1000000)⟩, ⟨123, true, (8209/40000)⟩, ⟨189, true, (372187/1000000)⟩, ⟨489, true, (175423/500000)⟩, ⟨478, true, (79357/250000)⟩, ⟨149, true, (3099/10000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨168, true, (9161/50000)⟩, ⟨358, true, (125301/1000000)⟩, ⟨138, true, (123289/1000000)⟩, ⟨489, true, (175423/500000)⟩, ⟨478, true, (79357/250000)⟩, ⟨149, true, (3099/10000)⟩, ⟨148, true, (407609/1000000)⟩, ⟨235, true, (177713/500000)⟩, ⟨14, true, (414253/1000000)⟩, ⟨468, true, (32857/250000)⟩, ⟨368, true, (97769/1000000)⟩, ⟨134, false, (656137/1000000)⟩, ⟨589, true, (80409/200000)⟩, ⟨145, true, (343863/1000000)⟩, ⟨359, true, (425111/1000000)⟩, ⟨357, true, (160499/500000)⟩, ⟨369, true, (5989/40000)⟩, ⟨367, true, (111203/1000000)⟩, ⟨269, true, (353439/1000000)⟩, ⟨189, false, (32276474509/50000000000)⟩, ⟨158, false, (81458629481/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 16, 19, 21, 24, 25, 26, 28, 29, 43, 44, 45, 50, 51, 54, 55, 56, 57, 59, 60, 62, 63, 64, 66, 68, 69, 70, 72, 73] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 62, [29, 27, 17, 13, 15, 28, 11], ⟨567, true, (116957/1000000)⟩⟩, ⟨.polynomial 63, [30, 7, 11, 14, 2, 29, 12], ⟨568, true, (126771/1000000)⟩⟩, ⟨.polynomial 58, [31, 7, 18, 15, 16, 30, 13], ⟨569, true, (91323/500000)⟩⟩, ⟨.polynomial 22, [33, 25, 5, 0, 4, 26, 23], ⟨369, true, (4681/31250)⟩⟩, ⟨.polynomial 25, [17, 25, 30, 7, 31, 16, 23], ⟨457, true, (79003/500000)⟩⟩, ⟨.polynomial 61, [34, 1, 2], ⟨359, true, (212719/500000)⟩⟩, ⟨.polynomial 36, [1, 33, 32], ⟨145, true, (172003/500000)⟩⟩, ⟨.polynomial 37, [35, 16, 7], ⟨148, true, (12739/31250)⟩⟩]
def state56 : List Endpoint := [⟨148, true, (12739/31250)⟩, ⟨145, true, (172003/500000)⟩, ⟨359, true, (212719/500000)⟩, ⟨457, true, (79003/500000)⟩, ⟨369, true, (4681/31250)⟩, ⟨569, true, (91323/500000)⟩, ⟨568, true, (126771/1000000)⟩, ⟨567, true, (116957/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 39, [34, 7, 32], ⟨156, true, (302957/1000000)⟩⟩, ⟨.polynomial 40, [7, 6, 31], ⟨589, true, (402417/1000000)⟩⟩, ⟨.polynomial 43, [3], ⟨134, false, (327997/500000)⟩⟩]
def state57 : List Endpoint := [⟨134, false, (327997/500000)⟩, ⟨589, true, (402417/1000000)⟩, ⟨156, true, (302957/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-414253/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-177713/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((327997/500000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-212719/500000),[])]
def factor10 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-402417/1000000),[])]
def factor11 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-347/500),[])]
def factor12 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((327997/500000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-302957/1000000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-79357/250000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-9161/50000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-353439/1000000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor28 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-12739/31250),[])]
def factor29 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-3099/10000),[])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨49, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (414253/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((414253/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨235, true, (177713/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((177713/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (327997/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((327997/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (212719/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((212719/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (402417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((402417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (172003/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((172003/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (302957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((302957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (79357/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((79357/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (9161/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((9161/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (353439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((353439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨148, true, (12739/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((12739/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (3099/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((3099/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((128727/1000000),(71879/250000)), ((126179/1000000),(49273/100000)), ((14301/25000),(847999/1000000)), ((437813/1000000),(370277/500000)), ((14301/25000),(847999/1000000)), ((271483/500000),(216443/250000)), ((479093/1000000),(755139/1000000)), ((374527/1000000),(628211/1000000)), ((109327/500000),(259113/500000)), ((18171/31250),(838137/1000000)), ((15427/20000),1), ((128719/1000000),(263577/1000000)), ((126179/1000000),(410487/1000000)), ((430573/500000),1)]

def box0 : Box := [((127051/1000000),(289059/1000000)), ((124681/1000000),(501229/1000000)), ((560593/1000000),(171331/200000)), ((424983/1000000),(775813/1000000)), ((560593/1000000),(171331/200000)), ((67663/125000),(872949/1000000)), ((92771/200000),(190943/250000)), ((358201/1000000),(321971/500000)), ((217671/1000000),(33699/62500)), ((113673/200000),(844367/1000000)), ((752427/1000000),1), ((127053/1000000),(267833/1000000)), ((124681/1000000),(44159/100000)), ((429097/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127051/1000000)⟩, ⟨1,1,true,(124681/1000000)⟩, ⟨2,13,true,(429097/500000)⟩, ⟨3,5,true,(67663/125000)⟩, ⟨4,12,true,(124681/1000000)⟩, ⟨5,11,true,(127053/1000000)⟩, ⟨6,1,false,(501229/1000000)⟩, ⟨7,10,true,(752427/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127051/1000000),(289059/1000000)), ((124681/1000000),(501229/1000000)), ((560593/1000000),(171331/200000)), ((424983/1000000),(46451/62500)), ((284011/500000),(171331/200000)), ((67663/125000),(872949/1000000)), ((92771/200000),(190943/250000)), ((358201/1000000),(316287/500000)), ((217671/1000000),(262737/500000)), ((113673/200000),(844367/1000000)), ((752427/1000000),1), ((127053/1000000),(266627/1000000)), ((124681/1000000),(209477/500000)), ((429097/500000),1)]
def cutGroup1 : List Cut := [⟨8,3,false,(745891/1000000)⟩, ⟨9,12,false,(431217/1000000)⟩, ⟨10,12,false,(209477/500000)⟩, ⟨11,4,true,(284011/500000)⟩, ⟨11,11,false,(266627/1000000)⟩, ⟨12,3,false,(46451/62500)⟩, ⟨13,7,false,(316287/500000)⟩, ⟨14,8,false,(262737/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127051/1000000),(289059/1000000)), ((124681/1000000),(501229/1000000)), ((284011/500000),(424533/500000)), ((424983/1000000),(46451/62500)), ((284011/500000),(171331/200000)), ((67663/125000),(872949/1000000)), ((11953/25000),(152731/200000)), ((359311/1000000),(316287/500000)), ((217681/1000000),(262737/500000)), ((28659/50000),(842321/1000000)), ((752427/1000000),1), ((127053/1000000),(266627/1000000)), ((124681/1000000),(209477/500000)), ((429097/500000),1)]
def cutGroup2 : List Cut := [⟨15,9,false,(842321/1000000)⟩, ⟨16,7,true,(359311/1000000)⟩, ⟨17,9,true,(28659/50000)⟩, ⟨18,8,true,(217681/1000000)⟩, ⟨19,6,false,(152731/200000)⟩, ⟨20,6,true,(11953/25000)⟩, ⟨21,2,true,(284011/500000)⟩, ⟨22,2,false,(424533/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((16053/125000),(289059/1000000)), ((25027/200000),(499473/1000000)), ((284011/500000),(424533/500000)), ((53137/125000),(46451/62500)), ((284011/500000),(424533/500000)), ((67663/125000),(13619/15625)), ((11953/25000),(152731/200000)), ((359311/1000000),(316287/500000)), ((217681/1000000),(262737/500000)), ((28659/50000),(842321/1000000)), ((752427/1000000),1), ((127053/1000000),(266627/1000000)), ((24981/200000),(209477/500000)), ((429097/500000),1)]
def cutGroup3 : List Cut := [⟨23,4,false,(424533/500000)⟩, ⟨24,5,false,(13619/15625)⟩, ⟨25,12,true,(24981/200000)⟩, ⟨26,1,true,(24981/200000)⟩, ⟨27,1,false,(499473/1000000)⟩, ⟨27,3,true,(53137/125000)⟩, ⟨0,0,true,(16053/125000)⟩, ⟨1,1,true,(25027/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((16053/125000),(144501/500000)), ((25027/200000),(12341/25000)), ((284011/500000),(10609/12500)), ((53137/125000),(46451/62500)), ((284011/500000),(424533/500000)), ((542677/1000000),(13619/15625)), ((11953/25000),(152731/200000)), ((359311/1000000),(316287/500000)), ((217681/1000000),(262737/500000)), ((28659/50000),(842321/1000000)), ((767821/1000000),1), ((25693/200000),(266627/1000000)), ((25027/200000),(209477/500000)), ((859479/1000000),1)]
def cutGroup4 : List Cut := [⟨2,0,false,(144501/500000)⟩, ⟨2,13,true,(859479/1000000)⟩, ⟨3,5,true,(542677/1000000)⟩, ⟨4,12,true,(25027/200000)⟩, ⟨5,11,true,(25693/200000)⟩, ⟨6,1,false,(12341/25000)⟩, ⟨7,2,false,(10609/12500)⟩, ⟨7,10,true,(767821/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((16053/125000),(144501/500000)), ((25027/200000),(12341/25000)), ((284011/500000),(10609/12500)), ((434661/1000000),(185249/250000)), ((57139/100000),(424533/500000)), ((542677/1000000),(868837/1000000)), ((11953/25000),(152731/200000)), ((359311/1000000),(314997/500000)), ((217681/1000000),(262737/500000)), ((28659/50000),(842321/1000000)), ((767821/1000000),1), ((25693/200000),(32991/125000)), ((25027/200000),(411669/1000000)), ((859479/1000000),1)]
def cutGroup5 : List Cut := [⟨8,3,false,(185543/250000)⟩, ⟨28,3,true,(434661/1000000)⟩, ⟨10,12,false,(411669/1000000)⟩, ⟨11,4,true,(57139/100000)⟩, ⟨11,11,false,(32991/125000)⟩, ⟨12,3,false,(185249/250000)⟩, ⟨29,5,false,(868837/1000000)⟩, ⟨13,7,false,(314997/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((16053/125000),(144501/500000)), ((25027/200000),(12341/25000)), ((57139/100000),(10609/12500)), ((434661/1000000),(185249/250000)), ((57139/100000),(424533/500000)), ((542677/1000000),(868837/1000000)), ((239287/500000),(377969/500000)), ((73867/200000),(314997/500000)), ((43627/200000),(65023/125000)), ((18109/31250),(839663/1000000)), ((767821/1000000),1), ((25693/200000),(32991/125000)), ((25027/200000),(411669/1000000)), ((859479/1000000),1)]
def cutGroup6 : List Cut := [⟨14,8,false,(65023/125000)⟩, ⟨15,9,false,(839663/1000000)⟩, ⟨16,7,true,(73867/200000)⟩, ⟨17,9,true,(18109/31250)⟩, ⟨18,8,true,(43627/200000)⟩, ⟨19,6,false,(377969/500000)⟩, ⟨20,6,true,(239287/500000)⟩, ⟨21,2,true,(57139/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((128713/1000000),(144501/500000)), ((62811/500000),(12341/25000)), ((57139/100000),(212039/250000)), ((434661/1000000),(185249/250000)), ((57139/100000),(212039/250000)), ((542677/1000000),(868837/1000000)), ((239287/500000),(377969/500000)), ((73867/200000),(314997/500000)), ((43627/200000),(65023/125000)), ((18109/31250),(839663/1000000)), ((767821/1000000),1), ((64263/500000),(32991/125000)), ((62811/500000),(411669/1000000)), ((859479/1000000),1)]
def cutGroup7 : List Cut := [⟨21,4,false,(10609/12500)⟩, ⟨30,0,true,(64263/500000)⟩, ⟨31,11,true,(64263/500000)⟩, ⟨22,2,false,(212039/250000)⟩, ⟨23,4,false,(212039/250000)⟩, ⟨25,12,true,(62811/500000)⟩, ⟨26,1,true,(62811/500000)⟩, ⟨0,0,true,(128713/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128713/1000000),(71879/250000)), ((62827/500000),(49273/100000)), ((57139/100000),(212027/250000)), ((434661/1000000),(185249/250000)), ((57139/100000),(212039/250000)), ((271483/500000),(868837/1000000)), ((239287/500000),(377969/500000)), ((73867/200000),(314997/500000)), ((43627/200000),(65023/125000)), ((18109/31250),(839663/1000000)), ((767821/1000000),1), ((128719/1000000),(32991/125000)), ((62827/500000),(411669/1000000)), ((430573/500000),1)]
def cutGroup8 : List Cut := [⟨1,1,true,(62827/500000)⟩, ⟨2,0,false,(71879/250000)⟩, ⟨2,13,true,(430573/500000)⟩, ⟨3,5,true,(271483/500000)⟩, ⟨4,12,true,(62827/500000)⟩, ⟨5,11,true,(128719/1000000)⟩, ⟨6,1,false,(49273/100000)⟩, ⟨7,2,false,(212027/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128713/1000000),(71879/250000)), ((62827/500000),(49273/100000)), ((57139/100000),(212027/250000)), ((437813/1000000),(370277/500000)), ((14301/25000),(212039/250000)), ((271483/500000),(216443/250000)), ((239287/500000),(377969/500000)), ((73867/200000),(314997/500000)), ((43627/200000),(65023/125000)), ((18109/31250),(839663/1000000)), ((15427/20000),1), ((128719/1000000),(263577/1000000)), ((62827/500000),(410487/1000000)), ((430573/500000),1)]
def cutGroup9 : List Cut := [⟨7,10,true,(15427/20000)⟩, ⟨8,3,false,(740779/1000000)⟩, ⟨28,3,true,(437813/1000000)⟩, ⟨10,12,false,(410487/1000000)⟩, ⟨11,4,true,(14301/25000)⟩, ⟨11,11,false,(263577/1000000)⟩, ⟨12,3,false,(370277/500000)⟩, ⟨29,5,false,(216443/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((128713/1000000),(71879/250000)), ((62827/500000),(49273/100000)), ((57139/100000),(212027/250000)), ((437813/1000000),(370277/500000)), ((14301/25000),(212039/250000)), ((271483/500000),(216443/250000)), ((479093/1000000),(755139/1000000)), ((374527/1000000),(628211/1000000)), ((109327/500000),(259113/500000)), ((18171/31250),(838137/1000000)), ((15427/20000),1), ((128719/1000000),(263577/1000000)), ((62827/500000),(410487/1000000)), ((430573/500000),1)]
def cutGroup10 : List Cut := [⟨13,7,false,(628211/1000000)⟩, ⟨14,8,false,(259113/500000)⟩, ⟨15,9,false,(838137/1000000)⟩, ⟨16,7,true,(374527/1000000)⟩, ⟨17,9,true,(18171/31250)⟩, ⟨18,8,true,(109327/500000)⟩, ⟨19,6,false,(755139/1000000)⟩, ⟨20,6,true,(479093/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,2,true,(14301/25000)⟩, ⟨21,4,false,(212027/250000)⟩, ⟨30,0,true,(128727/1000000)⟩, ⟨22,2,false,(847999/1000000)⟩, ⟨23,4,false,(847999/1000000)⟩, ⟨25,12,true,(126179/1000000)⟩, ⟨26,1,true,(126179/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  exact coordinate_bounds p hbox hs hstate57


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmppp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmpppmpp
