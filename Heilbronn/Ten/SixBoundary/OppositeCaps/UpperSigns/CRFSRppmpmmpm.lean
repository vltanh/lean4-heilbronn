module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRppmpm

/-! The scalar contradiction of the CR/FS route Rppmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmpmmpm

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

open UpperSigns.CR_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (1,7,8) false, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (7,4,0) false, Bracket.fact (7,2,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((1932787201471489/31500500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-206718151891/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-28587749113/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-17999851323/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-2011858677/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-148116573/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((3268223/138050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1035281862597/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((4337477/62750000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-307115747951041/2761000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-11021/125000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-97051345111/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1442649057283/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb18 := (Bracket.fact (8,9,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (8,9,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  let tb20 := (Bracket.fact (1,7,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 4, .central true, .hull 3, false, false⟩]) ht19 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨489, false, (43205365309/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (37063771/125500000)⟩, ⟨389, false, (9061784762071/13805000000000)⟩, ⟨379, false, (84468609787337/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (357947/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨347, false, (1499409847/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (357947/1000000)⟩, ⟨278, false, (41828571259/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (142626879202517/251000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (136433397242941/251000000000000)⟩, ⟨19, false, (392931/2008000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51185185607/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69741323/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (642053/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (114566602757059/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (28587749113/200000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5687241927/31500500000)⟩, ⟨39, true, (14704150807567/50200000000000)⟩, ⟨37, true, (206718151891/1000000000000)⟩, ⟨13, true, (145994505511/1000000000000)⟩, ⟨35, true, (642053/1000000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (43205365309/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43205365309/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (37063771/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((37063771/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (9061784762071/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((9061784762071/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (84468609787337/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((84468609787337/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (357947/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((357947/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51185185607/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51185185607/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (67651983/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((67651983/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (1499409847/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((1499409847/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (357947/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((357947/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (41828571259/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((41828571259/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (142626879202517/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((142626879202517/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (136433397242941/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((136433397242941/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (392931/2008000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((392931/2008000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (51185185607/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51185185607/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (69741323/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((69741323/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25813258073/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25813258073/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (642053/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-642053/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (114566602757059/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-114566602757059/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (28587749113/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-28587749113/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5687241927/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5687241927/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (14704150807567/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-14704150807567/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (206718151891/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-206718151891/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (145994505511/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-145994505511/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (642053/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-642053/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (114566602757059/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-114566602757059/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [[(-1,[23, 349]), (1,[34, 239]), (-1,[39, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [[(-1,[347, 679]), (-1,[367, 479]), (1,[379, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (-1,[378, 579]), (1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (1,[379, 489]), (-1,[389, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 6 7 9
def clause : Clause := [[(-1,[367, 249]), (-1,[679, 234]), (-1,[379, 246]), (1,[369, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (-1,[46, 239]), (1,[26, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (-1,[457, 39]), (-1,[57, 349]), (1,[47, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (1,[17, 489]), (-1,[47, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(-1,[234, 469]), (-1,[246, 349]), (1,[249, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [[(1,[124, 39]), (-1,[149, 23]), (-1,[129, 34]), (-1,[249, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (-1,[57]), (1,[37]), (1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def terms : SignedPoly := earSupportTerms (0,3,4,9,1) true (205209/62500)
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (-1,[378, 179]), (1,[379, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨2,3,5,1,6⟩
def clause : Clause := [[(1,[235, 126]), (-1,[123, 256]), (-1,[236, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(-1,[357, 679]), (-1,[367, 579]), (1,[379, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 1 3 4 7 8
def clause : Clause := [[(1,[347, 128]), (-1,[478, 123]), (-1,[378, 124]), (1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [[(-1,[35, 479]), (1,[357, 49]), (-1,[57, 349]), (-1,[37, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(-1,[23, 136]), (-1,[13, 236]), (1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(-1,[236, 469]), (-1,[246, 369]), (1,[269, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 4 0 3 1 9
def clause : Clause := [[(-1,[13, 249]), (-1,[139, 24]), (-1,[19, 234]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 3 9 0 4 5 6
def clause : Clause := [[(-1,[45, 369]), (-1,[456, 39]), (1,[56, 349]), (-1,[46, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(-1,[367, 149]), (-1,[679, 134]), (1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [[(-1,[234, 679]), (1,[349, 267]), (-1,[249, 367]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (3,4,7,8)
def clause : Clause := [[(1,[347]), (-1,[378]), (1,[348]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (3,4,8,9)
def clause : Clause := [[(1,[348]), (-1,[389]), (1,[349]), (-1,[489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (-1,[236, 137]), (1,[237, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(-1,[236, 167]), (-1,[126, 367]), (1,[267, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (1,[267, 369]), (-1,[269, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨6,3,4,7,9⟩
def clause : Clause := [[(-1,[346, 679]), (-1,[367, 469]), (1,[369, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [[(-1,[237, 467]), (-1,[247, 367]), (1,[267, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,2,3,6,9⟩
def clause : Clause := [[(-1,[237, 679]), (1,[267, 379]), (-1,[279, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨9,3,4,6,7⟩
def clause : Clause := [[(-1,[349, 679]), (-1,[369, 479]), (1,[379, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [[(-1,[139, 679]), (-1,[369, 179]), (1,[379, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 3 1 4 6 7 9
def clause : Clause := [[(-1,[467, 139]), (-1,[679, 134]), (-1,[479, 136]), (1,[469, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 7 2 4 6 9
def clause : Clause := [[(-1,[246, 379]), (-1,[469, 237]), (1,[269, 347]), (-1,[249, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.1
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 0 3 4 9 1 true (27/40) (833/1000) (38/125) (205209/62500) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,4) true (27/40) (114566602757059/251000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,3,4) true (114566602757059/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-114566602757059/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,9) true (833/1000) (347/500) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 71, 33], ⟨89, true, (164469/500000)⟩⟩, ⟨.polynomial 1, [19, 68, 47], ⟨126, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [70, 65, 69, 66, 21], ⟨126, true, (98417/500000)⟩⟩, ⟨.polynomial 3, [90, 58, 83, 73, 33], ⟨239, true, (28001/250000)⟩⟩, ⟨.polynomial 4, [88, 57, 85, 62, 14], ⟨36, true, (51827/500000)⟩⟩, ⟨.polynomial 5, [74, 60, 1, 61, 8], ⟨234, true, (114193/1000000)⟩⟩, ⟨.polynomial 6, [0, 52, 73, 65, 24], ⟨346, true, (21997/200000)⟩⟩, ⟨.polynomial 7, [1, 50, 72, 63, 15], ⟨248, true, (23731/200000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (23731/200000)⟩, ⟨346, true, (21997/200000)⟩, ⟨234, true, (114193/1000000)⟩, ⟨36, true, (51827/500000)⟩, ⟨239, true, (28001/250000)⟩, ⟨126, true, (98417/500000)⟩, ⟨126, false, (100899/200000)⟩, ⟨89, true, (164469/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 52, 73, 53, 26], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [92, 50, 84, 63, 33], ⟨357, true, (36189/200000)⟩⟩, ⟨.polynomial 10, [95, 54, 83, 78, 37], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [78, 53, 74, 57, 9], ⟨456, true, (102863/1000000)⟩⟩, ⟨.polynomial 12, [69, 46, 65, 3, 16], ⟨467, true, (3301/31250)⟩⟩, ⟨.polynomial 13, [70, 45, 65, 4, 17], ⟨478, true, (40673/250000)⟩⟩, ⟨.polynomial 14, [4, 46, 66, 52, 18], ⟨578, true, (63553/500000)⟩⟩, ⟨.polynomial 15, [95, 59, 88, 70, 40], ⟨139, true, (11297/100000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (11297/100000)⟩, ⟨578, true, (63553/500000)⟩, ⟨478, true, (40673/250000)⟩, ⟨467, true, (3301/31250)⟩, ⟨456, true, (102863/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (36189/200000)⟩, ⟨479, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 56, 0, 63, 21], ⟨149, true, (99667/1000000)⟩⟩, ⟨.polynomial 17, [72, 49, 68, 8, 17], ⟨379, true, (68057/500000)⟩⟩, ⟨.polynomial 18, [2, 50, 69, 54, 22], ⟨189, true, (108321/1000000)⟩⟩, ⟨.polynomial 19, [55, 102, 1, 95, 3, 94, 41], ⟨137, true, (163931/1000000)⟩⟩, ⟨.polynomial 20, [57, 14, 73, 88, 0, 87, 37], ⟨136, true, (79551/500000)⟩⟩, ⟨.polynomial 21, [74, 86, 55, 15, 3, 88, 38], ⟨369, true, (154549/1000000)⟩⟩, ⟨.polynomial 22, [108, 0, 89, 102, 99, 18, 30], ⟨26, true, (99423/1000000)⟩⟩, ⟨.polynomial 23, [102, 5, 72, 103, 98, 78, 28], ⟨47, true, (154527/1000000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (154527/1000000)⟩, ⟨26, true, (99423/1000000)⟩, ⟨369, true, (154549/1000000)⟩, ⟨136, true, (79551/500000)⟩, ⟨137, true, (163931/1000000)⟩, ⟨189, true, (108321/1000000)⟩, ⟨379, true, (68057/500000)⟩, ⟨149, true, (99667/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [107, 69, 99, 83, 105, 74, 51], ⟨357, true, (198919/1000000)⟩⟩, ⟨.polynomial 25, [86, 8, 57, 93, 85, 70, 26], ⟨279, true, (78551/500000)⟩⟩, ⟨.polynomial 26, [78, 9, 58, 85, 77, 71, 27], ⟨379, true, (78551/500000)⟩⟩, ⟨.polynomial 27, [113, 68, 95, 102, 112, 76, 54], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 28, [111, 62, 102, 81, 108, 67, 33], ⟨67, true, (74967/500000)⟩⟩, ⟨.polynomial 29, [88, 63, 12, 82, 13, 16, 37], ⟨167, true, (105537/1000000)⟩⟩, ⟨.polynomial 30, [89, 62, 13, 82, 14, 16, 38], ⟨178, true, (136289/1000000)⟩⟩, ⟨.polynomial 31, [114, 67, 107, 4, 113, 69, 38], ⟨79, true, (133623/1000000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (133623/1000000)⟩, ⟨178, true, (136289/1000000)⟩, ⟨167, true, (105537/1000000)⟩, ⟨67, true, (74967/500000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨379, true, (78551/500000)⟩, ⟨279, true, (78551/500000)⟩, ⟨357, true, (198919/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [110, 64, 77, 31, 8, 13, 32], ⟨17, true, (2137/20000)⟩⟩, ⟨.polynomial 33, [101, 65, 78, 93, 99, 14, 33], ⟨127, true, (176017/1000000)⟩⟩, ⟨.polynomial 34, [93, 66, 79, 85, 91, 15, 34], ⟨137, true, (176017/1000000)⟩⟩, ⟨.polynomial 35, [12, 112, 102], ⟨24, true, (285423/1000000)⟩⟩, ⟨.polynomial 36, [12, 3, 81], ⟨14, true, (354377/1000000)⟩⟩, ⟨.polynomial 37, [112, 4, 78], ⟨15, true, (5857/20000)⟩⟩, ⟨.polynomial 38, [113, 6, 76], ⟨59, true, (319623/1000000)⟩⟩, ⟨.polynomial 39, [106, 102, 27], ⟨245, true, (288863/1000000)⟩⟩]
def state4 : List Endpoint := [⟨245, true, (288863/1000000)⟩, ⟨59, true, (319623/1000000)⟩, ⟨15, true, (5857/20000)⟩, ⟨14, true, (354377/1000000)⟩, ⟨24, true, (285423/1000000)⟩, ⟨137, true, (176017/1000000)⟩, ⟨127, true, (176017/1000000)⟩, ⟨17, true, (2137/20000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [33, 93, 27], ⟨347, true, (308617/1000000)⟩⟩, ⟨.polynomial 41, [49, 14, 32], ⟨347, false, (55211/100000)⟩⟩, ⟨.polynomial 42, [47, 15, 80], ⟨357, false, (502887/1000000)⟩⟩, ⟨.polynomial 42, [18, 16, 81], ⟨359, true, (449021/1000000)⟩⟩, ⟨.polynomial 43, [89, 31, 14], ⟨146, true, (304169/1000000)⟩⟩, ⟨.polynomial 44, [90, 31, 14], ⟨148, true, (391981/1000000)⟩⟩, ⟨.polynomial 45, [33, 37, 80], ⟨469, true, (301871/1000000)⟩⟩, ⟨.polynomial 46, [99, 4], ⟨358, true, (141849/1000000)⟩⟩]
def state5 : List Endpoint := [⟨358, true, (141849/1000000)⟩, ⟨469, true, (301871/1000000)⟩, ⟨148, true, (391981/1000000)⟩, ⟨146, true, (304169/1000000)⟩, ⟨359, true, (449021/1000000)⟩, ⟨357, false, (502887/1000000)⟩, ⟨347, false, (55211/100000)⟩, ⟨347, true, (308617/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨358, true, (141849/1000000)⟩, ⟨469, true, (301871/1000000)⟩, ⟨148, true, (391981/1000000)⟩, ⟨146, true, (304169/1000000)⟩, ⟨359, true, (449021/1000000)⟩, ⟨347, false, (55211/100000)⟩, ⟨347, true, (308617/1000000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨59, true, (319623/1000000)⟩, ⟨15, true, (5857/20000)⟩, ⟨14, true, (354377/1000000)⟩, ⟨24, true, (285423/1000000)⟩, ⟨137, true, (176017/1000000)⟩, ⟨127, true, (176017/1000000)⟩, ⟨17, true, (2137/20000)⟩, ⟨79, true, (133623/1000000)⟩, ⟨167, true, (105537/1000000)⟩, ⟨67, true, (74967/500000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨379, true, (78551/500000)⟩, ⟨279, true, (78551/500000)⟩, ⟨357, true, (198919/1000000)⟩, ⟨47, true, (154527/1000000)⟩, ⟨26, true, (99423/1000000)⟩, ⟨369, true, (154549/1000000)⟩, ⟨136, true, (79551/500000)⟩, ⟨149, true, (99667/1000000)⟩, ⟨139, true, (11297/100000)⟩, ⟨578, true, (63553/500000)⟩, ⟨456, true, (102863/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨248, true, (23731/200000)⟩, ⟨346, true, (21997/200000)⟩, ⟨234, true, (114193/1000000)⟩, ⟨36, true, (51827/500000)⟩, ⟨239, true, (28001/250000)⟩, ⟨126, true, (98417/500000)⟩, ⟨489, false, (43205365309/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (37063771/125500000)⟩, ⟨389, false, (9061784762071/13805000000000)⟩, ⟨379, false, (84468609787337/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (357947/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (357947/1000000)⟩, ⟨278, false, (41828571259/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (142626879202517/251000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (136433397242941/251000000000000)⟩, ⟨19, false, (392931/2008000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51185185607/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69741323/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (642053/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5687241927/31500500000)⟩, ⟨39, true, (14704150807567/50200000000000)⟩, ⟨35, true, (642053/1000000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 36, 37, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 88, 89, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104, 107, 110, 111, 113, 115, 116, 117, 120, 121, 123, 125, 127, 128, 131, 132, 133, 135] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [33], ⟨123, true, (114193/1000000)⟩⟩, ⟨.polynomial 48, [10], ⟨13, true, (5857/20000)⟩⟩, ⟨.polynomial 49, [87], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 35, 98, 37, 97, 24, 81], ⟨567, true, (5251/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [67, 79, 18, 26, 66, 61], ⟨78, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [68, 80, 19, 27, 13, 81, 78], ⟨579, true, (120989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 80, 20, 100, 29, 93, 42], ⟨267, true, (13567/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [65, 1, 22, 101, 18, 14, 95], ⟨247, true, (85923/250000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (85923/250000)⟩, ⟨267, true, (13567/125000)⟩, ⟨579, true, (120989/1000000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨567, true, (5251/50000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (5857/20000)⟩, ⟨123, true, (114193/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [66, 2, 23, 102, 103, 37, 9], ⟨467, true, (124429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [4, 80, 101, 26, 105, 87, 86], ⟨456, true, (13167/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [65, 0, 97, 99, 61, 7], ⟨156, false, (151119/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,9, true⟩, [66, 1, 98, 100, 61, 50], ⟨569, false, (545853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [66, 15, 48, 101, 64, 42], ⟨269, false, (117253/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [67, 16, 49, 102, 46, 98], ⟨346, true, (7079/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [68, 89, 27, 6, 45, 16], ⟨478, true, (166293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [69, 90, 28, 7, 103, 41], ⟨479, true, (56359/500000)⟩⟩]
def state7 : List Endpoint := [⟨479, true, (56359/500000)⟩, ⟨478, true, (166293/1000000)⟩, ⟨346, true, (7079/62500)⟩, ⟨269, false, (117253/250000)⟩, ⟨569, false, (545853/1000000)⟩, ⟨156, false, (151119/250000)⟩, ⟨456, true, (13167/125000)⟩, ⟨467, true, (124429/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [69, 7, 9, 105, 107, 100, 96], ⟨368, true, (123441/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [66, 88, 103, 10, 24, 95, 94], ⟨456, true, (24087/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [65, 93, 30, 24, 119, 29, 118], ⟨27, true, (65821/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [66, 94, 31, 25, 67, 16], ⟨457, false, (133887/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [67, 95, 32, 26, 24, 96, 93], ⟨579, true, (5231/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [26, 12, 102, 7, 122, 32, 2], ⟨26, true, (133339/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [27, 13, 103, 8, 21, 112, 35], ⟨126, true, (224541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [28, 14, 104, 9, 58, 111, 43], ⟨269, true, (219289/1000000)⟩⟩]
def state8 : List Endpoint := [⟨269, true, (219289/1000000)⟩, ⟨126, true, (224541/1000000)⟩, ⟨26, true, (133339/1000000)⟩, ⟨579, true, (5231/40000)⟩, ⟨457, false, (133887/500000)⟩, ⟨27, true, (65821/500000)⟩, ⟨456, true, (24087/200000)⟩, ⟨368, true, (123441/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨269, true, (219289/1000000)⟩, ⟨126, true, (224541/1000000)⟩, ⟨26, true, (133339/1000000)⟩, ⟨579, true, (5231/40000)⟩, ⟨457, false, (133887/500000)⟩, ⟨456, true, (24087/200000)⟩, ⟨368, true, (123441/1000000)⟩, ⟨479, true, (56359/500000)⟩, ⟨478, true, (166293/1000000)⟩, ⟨346, true, (7079/62500)⟩, ⟨269, false, (117253/250000)⟩, ⟨569, false, (545853/1000000)⟩, ⟨156, false, (151119/250000)⟩, ⟨467, true, (124429/1000000)⟩, ⟨567, true, (5251/50000)⟩, ⟨13, true, (5857/20000)⟩, ⟨358, true, (141849/1000000)⟩, ⟨469, true, (301871/1000000)⟩, ⟨347, false, (55211/100000)⟩, ⟨347, true, (308617/1000000)⟩, ⟨14, true, (354377/1000000)⟩, ⟨79, true, (133623/1000000)⟩, ⟨167, true, (105537/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨379, true, (78551/500000)⟩, ⟨357, true, (198919/1000000)⟩, ⟨47, true, (154527/1000000)⟩, ⟨369, true, (154549/1000000)⟩, ⟨136, true, (79551/500000)⟩, ⟨149, true, (99667/1000000)⟩, ⟨139, true, (11297/100000)⟩, ⟨578, true, (63553/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (114193/1000000)⟩, ⟨489, false, (43205365309/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (37063771/125500000)⟩, ⟨389, false, (9061784762071/13805000000000)⟩, ⟨379, false, (84468609787337/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (357947/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (357947/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (392931/2008000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51185185607/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69741323/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (642053/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (14704150807567/50200000000000)⟩, ⟨35, true, (642053/1000000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 22, 24, 25, 29, 30, 34, 39, 40, 42, 43, 45, 46, 48, 49, 50, 51, 52, 54, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 78, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [18, 13, 70, 9, 45, 4], ⟨456, false, (139577/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,3, false⟩, [43, 18, 28, 10, 87, 85], ⟨36, true, (127661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [44, 19, 29, 11, 44], ⟨469, false, (272319/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [45, 10, 27, 22, 18, 23, 84], ⟨17, true, (42817/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [46, 11, 28, 23, 46], ⟨347, false, (542631/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [44, 8, 29, 30, 44], ⟨357, false, (58139/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [3, 67, 13, 19, 84, 7, 38], ⟨127, true, (225461/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [4, 68, 14, 20, 83, 7], ⟨279, true, (10243/62500)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (10243/62500)⟩, ⟨127, true, (225461/1000000)⟩, ⟨357, false, (58139/125000)⟩, ⟨347, false, (542631/1000000)⟩, ⟨17, true, (42817/250000)⟩, ⟨469, false, (272319/500000)⟩, ⟨36, true, (127661/1000000)⟩, ⟨456, false, (139577/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [5, 69, 15, 21, 82, 36, 38], ⟨137, true, (221731/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,3, false⟩, [20, 70, 12, 23, 94, 7, 93], ⟨37, true, (123547/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,5, true⟩, [21, 71, 13, 24, 9, 46], ⟨457, false, (241137/1000000)⟩⟩, ⟨.polynomial 50, [13, 94, 88], ⟨24, true, (319339/1000000)⟩⟩, ⟨.polynomial 51, [38, 8, 78], ⟨14, true, (83759/200000)⟩⟩, ⟨.polynomial 52, [39, 34, 20], ⟨49, true, (100217/250000)⟩⟩, ⟨.polynomial 53, [96, 10, 79], ⟨15, true, (89317/250000)⟩⟩, ⟨.polynomial 54, [92, 90, 20], ⟨245, true, (61287/200000)⟩⟩]
def state10 : List Endpoint := [⟨245, true, (61287/200000)⟩, ⟨15, true, (89317/250000)⟩, ⟨49, true, (100217/250000)⟩, ⟨14, true, (83759/200000)⟩, ⟨24, true, (319339/1000000)⟩, ⟨457, false, (241137/1000000)⟩, ⟨37, true, (123547/500000)⟩, ⟨137, true, (221731/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [64, 9, 82], ⟨247, false, (279017/500000)⟩⟩, ⟨.polynomial 56, [40, 9, 20], ⟨259, true, (213161/500000)⟩⟩, ⟨.polynomial 57, [27, 88, 31], ⟨347, true, (330693/1000000)⟩⟩, ⟨.polynomial 58, [89, 25, 81], ⟨378, true, (309441/1000000)⟩⟩, ⟨.polynomial 59, [26, 47, 80], ⟨389, true, (37099/100000)⟩⟩, ⟨.polynomial 60, [34, 28, 82], ⟨469, true, (330147/1000000)⟩⟩, ⟨.polynomial 61, [30, 29, 81], ⟨489, true, (372011/1000000)⟩⟩, ⟨.polynomial 62, [37, 26, 84], ⟨569, true, (65759/200000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (65759/200000)⟩, ⟨489, true, (372011/1000000)⟩, ⟨469, true, (330147/1000000)⟩, ⟨389, true, (37099/100000)⟩, ⟨378, true, (309441/1000000)⟩, ⟨347, true, (330693/1000000)⟩, ⟨259, true, (213161/500000)⟩, ⟨247, false, (279017/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [55, 27, 83], ⟨589, true, (350881/1000000)⟩⟩, ⟨.polynomial 64, [13, 57, 112, 101, 73], ⟨29, true, (2181/20000)⟩⟩, ⟨.polynomial 65, [114, 100, 41, 59, 83], ⟨123, true, (119571/1000000)⟩⟩, ⟨.polynomial 3, [115, 99, 111, 60, 84], ⟨239, true, (119579/1000000)⟩⟩, ⟨.polynomial 66, [116, 44, 113, 107, 83], ⟨235, true, (131189/1000000)⟩⟩, ⟨.polynomial 4, [115, 99, 19, 38, 24], ⟨36, true, (32451/250000)⟩⟩, ⟨.polynomial 5, [109, 102, 2, 103, 67], ⟨234, true, (115267/1000000)⟩⟩, ⟨.polynomial 67, [19, 100, 18, 15, 79], ⟨45, true, (95707/500000)⟩⟩]
def state12 : List Endpoint := [⟨45, true, (95707/500000)⟩, ⟨234, true, (115267/1000000)⟩, ⟨36, true, (32451/250000)⟩, ⟨235, true, (131189/1000000)⟩, ⟨239, true, (119579/1000000)⟩, ⟨123, true, (119571/1000000)⟩, ⟨29, true, (2181/20000)⟩, ⟨589, true, (350881/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [1, 10, 109, 104, 79], ⟨346, true, (117053/1000000)⟩⟩, ⟨.polynomial 7, [2, 10, 109, 106, 75], ⟨248, true, (6611/50000)⟩⟩, ⟨.polynomial 10, [121, 63, 115, 112, 88], ⟨129, true, (12253/125000)⟩⟩, ⟨.polynomial 69, [50, 99, 116, 106, 87], ⟨139, true, (65869/500000)⟩⟩, ⟨.polynomial 70, [113, 12, 111, 14, 35], ⟨269, true, (109763/500000)⟩⟩, ⟨.polynomial 70, [114, 13, 112, 15, 47], ⟨456, true, (130661/1000000)⟩⟩, ⟨.polynomial 13, [19, 97, 18, 45, 76], ⟨478, true, (24379/125000)⟩⟩, ⟨.polynomial 14, [64, 98, 19, 42, 77], ⟨578, true, (8761/50000)⟩⟩]
def state13 : List Endpoint := [⟨578, true, (8761/50000)⟩, ⟨478, true, (24379/125000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨269, true, (109763/500000)⟩, ⟨139, true, (65869/500000)⟩, ⟨129, true, (12253/125000)⟩, ⟨248, true, (6611/50000)⟩, ⟨346, true, (117053/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨578, true, (8761/50000)⟩, ⟨478, true, (24379/125000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨269, true, (109763/500000)⟩, ⟨139, true, (65869/500000)⟩, ⟨129, true, (12253/125000)⟩, ⟨248, true, (6611/50000)⟩, ⟨346, true, (117053/1000000)⟩, ⟨45, true, (95707/500000)⟩, ⟨234, true, (115267/1000000)⟩, ⟨36, true, (32451/250000)⟩, ⟨235, true, (131189/1000000)⟩, ⟨239, true, (119579/1000000)⟩, ⟨123, true, (119571/1000000)⟩, ⟨29, true, (2181/20000)⟩, ⟨589, true, (350881/1000000)⟩, ⟨569, true, (65759/200000)⟩, ⟨469, true, (330147/1000000)⟩, ⟨389, true, (37099/100000)⟩, ⟨378, true, (309441/1000000)⟩, ⟨259, true, (213161/500000)⟩, ⟨247, false, (279017/500000)⟩, ⟨245, true, (61287/200000)⟩, ⟨15, true, (89317/250000)⟩, ⟨49, true, (100217/250000)⟩, ⟨24, true, (319339/1000000)⟩, ⟨457, false, (241137/1000000)⟩, ⟨37, true, (123547/500000)⟩, ⟨137, true, (221731/1000000)⟩, ⟨127, true, (225461/1000000)⟩, ⟨357, false, (58139/125000)⟩, ⟨17, true, (42817/250000)⟩, ⟨456, false, (139577/500000)⟩, ⟨126, true, (224541/1000000)⟩, ⟨26, true, (133339/1000000)⟩, ⟨579, true, (5231/40000)⟩, ⟨479, true, (56359/500000)⟩, ⟨156, false, (151119/250000)⟩, ⟨467, true, (124429/1000000)⟩, ⟨13, true, (5857/20000)⟩, ⟨167, true, (105537/1000000)⟩, ⟨379, true, (78551/500000)⟩, ⟨489, false, (43205365309/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (37063771/125500000)⟩, ⟨389, false, (9061784762071/13805000000000)⟩, ⟨379, false, (84468609787337/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (357947/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (357947/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (392931/2008000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51185185607/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69741323/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (642053/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (642053/1000000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 36, 39, 41, 42, 43, 47, 52, 53, 55, 62, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [79, 72, 4, 74, 47], ⟨149, true, (20397/200000)⟩⟩, ⟨.polynomial 18, [5, 68, 19, 72, 47], ⟨189, true, (138929/1000000)⟩⟩, ⟨.polynomial 71, [1, 96, 7, 94, 85, 41, 58], ⟨39, true, (293743/1000000)⟩⟩, ⟨.polynomial 20, [43, 12, 80, 88, 31, 87, 24], ⟨136, true, (43603/250000)⟩⟩, ⟨.polynomial 72, [72, 26, 19, 88, 20, 10, 59], ⟨568, true, (119343/1000000)⟩⟩, ⟨.polynomial 23, [13, 46, 80, 2, 94, 84, 52], ⟨47, true, (16193/100000)⟩⟩, ⟨.polynomial 24, [97, 79, 95, 87, 33, 82, 68], ⟨357, true, (205541/1000000)⟩⟩, ⟨.polynomial 26, [26, 6, 74, 88, 25, 80, 50], ⟨379, true, (34689/200000)⟩⟩]
def state14 : List Endpoint := [⟨379, true, (34689/200000)⟩, ⟨357, true, (205541/1000000)⟩, ⟨47, true, (16193/100000)⟩, ⟨568, true, (119343/1000000)⟩, ⟨136, true, (43603/250000)⟩, ⟨39, true, (293743/1000000)⟩, ⟨189, true, (138929/1000000)⟩, ⟨149, true, (20397/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 73, [33, 24, 32, 90, 22, 10, 63], ⟨56, true, (89291/500000)⟩⟩, ⟨.polynomial 74, [34, 44, 92, 98, 23, 84, 70], ⟨257, true, (5733/40000)⟩⟩, ⟨.polynomial 75, [32, 81, 84, 39, 30, 83, 65], ⟨157, true, (101671/1000000)⟩⟩, ⟨.polynomial 29, [92, 80, 10, 88, 15, 49, 61], ⟨167, true, (111291/1000000)⟩⟩, ⟨.polynomial 30, [93, 79, 11, 31, 16, 13, 62], ⟨178, true, (37477/250000)⟩⟩, ⟨.polynomial 31, [104, 84, 36, 5, 52, 48, 62], ⟨79, true, (45629/250000)⟩⟩, ⟨.polynomial 76, [36, 83, 96, 50, 98, 49, 46], ⟨279, true, (22901/125000)⟩⟩, ⟨.polynomial 77, [106, 104, 45], ⟨37, true, (269941/1000000)⟩⟩]
def state15 : List Endpoint := [⟨37, true, (269941/1000000)⟩, ⟨279, true, (22901/125000)⟩, ⟨79, true, (45629/250000)⟩, ⟨178, true, (37477/250000)⟩, ⟨167, true, (111291/1000000)⟩, ⟨157, true, (101671/1000000)⟩, ⟨257, true, (5733/40000)⟩, ⟨56, true, (89291/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [105, 47, 5], ⟨15, true, (365939/1000000)⟩⟩, ⟨.polynomial 38, [106, 3, 52], ⟨59, true, (406291/1000000)⟩⟩, ⟨.polynomial 39, [102, 100, 20], ⟨245, true, (316661/1000000)⟩⟩, ⟨.polynomial 40, [26, 96, 57], ⟨347, true, (167241/500000)⟩⟩, ⟨.polynomial 41, [70, 12, 56], ⟨347, false, (32893/62500)⟩⟩, ⟨.polynomial 42, [68, 13, 56], ⟨357, false, (448769/1000000)⟩⟩, ⟨.polynomial 42, [15, 14, 57], ⟨359, true, (509761/1000000)⟩⟩, ⟨.polynomial 43, [96, 61, 11], ⟨146, true, (4109/12500)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (4109/12500)⟩, ⟨359, true, (509761/1000000)⟩, ⟨357, false, (448769/1000000)⟩, ⟨347, false, (32893/62500)⟩, ⟨347, true, (167241/500000)⟩, ⟨245, true, (316661/1000000)⟩, ⟨59, true, (406291/1000000)⟩, ⟨15, true, (365939/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [97, 25, 11], ⟨148, true, (21897/50000)⟩⟩, ⟨.polynomial 46, [44, 3], ⟨358, true, (34739/200000)⟩⟩, ⟨.polynomial 48, [9], ⟨13, true, (365939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [92, 34, 117, 37, 116, 20, 102], ⟨567, true, (26443/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [90, 101, 59, 22, 10, 102, 100], ⟨579, true, (131693/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [88, 24, 116, 20, 123, 40, 115], ⟨236, true, (24263/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [88, 1, 16, 119, 55, 11, 113], ⟨247, true, (185183/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [89, 2, 17, 120, 65, 113, 34], ⟨267, true, (59439/500000)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (59439/500000)⟩, ⟨247, true, (185183/500000)⟩, ⟨236, true, (24263/250000)⟩, ⟨579, true, (131693/1000000)⟩, ⟨567, true, (26443/250000)⟩, ⟨13, true, (365939/1000000)⟩, ⟨358, true, (34739/200000)⟩, ⟨148, true, (21897/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [90, 3, 18, 121, 122, 34, 49], ⟨467, true, (136831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [89, 9, 66, 117, 88, 38], ⟨269, false, (222187/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [90, 10, 67, 118, 15, 110], ⟨456, true, (16483/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [91, 108, 64, 4, 91], ⟨127, false, (413129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [92, 109, 65, 5, 91, 41], ⟨279, false, (92927/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [93, 110, 66, 6, 49, 87, 41], ⟨379, false, (78647/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [94, 111, 67, 7, 44, 13], ⟨478, true, (99541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [95, 112, 68, 8, 122, 38], ⟨479, true, (11673/100000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (11673/100000)⟩, ⟨478, true, (99541/500000)⟩, ⟨379, false, (78647/250000)⟩, ⟨279, false, (92927/250000)⟩, ⟨127, false, (413129/1000000)⟩, ⟨456, true, (16483/125000)⟩, ⟨269, false, (222187/500000)⟩, ⟨467, true, (136831/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨479, true, (11673/100000)⟩, ⟨478, true, (99541/500000)⟩, ⟨379, false, (78647/250000)⟩, ⟨279, false, (92927/250000)⟩, ⟨127, false, (413129/1000000)⟩, ⟨456, true, (16483/125000)⟩, ⟨269, false, (222187/500000)⟩, ⟨467, true, (136831/1000000)⟩, ⟨267, true, (59439/500000)⟩, ⟨247, true, (185183/500000)⟩, ⟨236, true, (24263/250000)⟩, ⟨567, true, (26443/250000)⟩, ⟨13, true, (365939/1000000)⟩, ⟨358, true, (34739/200000)⟩, ⟨359, true, (509761/1000000)⟩, ⟨347, false, (32893/62500)⟩, ⟨347, true, (167241/500000)⟩, ⟨15, true, (365939/1000000)⟩, ⟨37, true, (269941/1000000)⟩, ⟨279, true, (22901/125000)⟩, ⟨79, true, (45629/250000)⟩, ⟨167, true, (111291/1000000)⟩, ⟨157, true, (101671/1000000)⟩, ⟨257, true, (5733/40000)⟩, ⟨379, true, (34689/200000)⟩, ⟨357, true, (205541/1000000)⟩, ⟨47, true, (16193/100000)⟩, ⟨136, true, (43603/250000)⟩, ⟨189, true, (138929/1000000)⟩, ⟨149, true, (20397/200000)⟩, ⟨578, true, (8761/50000)⟩, ⟨139, true, (65869/500000)⟩, ⟨129, true, (12253/125000)⟩, ⟨346, true, (117053/1000000)⟩, ⟨234, true, (115267/1000000)⟩, ⟨123, true, (119571/1000000)⟩, ⟨29, true, (2181/20000)⟩, ⟨469, true, (330147/1000000)⟩, ⟨378, true, (309441/1000000)⟩, ⟨247, false, (279017/500000)⟩, ⟨24, true, (319339/1000000)⟩, ⟨457, false, (241137/1000000)⟩, ⟨137, true, (221731/1000000)⟩, ⟨127, true, (225461/1000000)⟩, ⟨156, false, (151119/250000)⟩, ⟨489, false, (43205365309/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (37063771/125500000)⟩, ⟨389, false, (9061784762071/13805000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (357947/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (357947/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (392931/2008000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51185185607/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69741323/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (642053/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (642053/1000000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 19, 20, 23, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 38, 39, 40, 44, 45, 47, 49, 53, 54, 57, 59, 61, 65, 66, 68, 69, 77, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [39, 7, 8, 86, 88, 82, 38], ⟨368, true, (129071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [55, 76, 43, 17, 97, 41, 96], ⟨27, true, (75129/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 77, 44, 18, 16, 78, 76], ⟨579, true, (6861/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [18, 10, 82, 36, 99, 43, 1], ⟨26, true, (145731/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [19, 11, 83, 37, 98, 22], ⟨36, true, (28139/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [20, 12, 84, 38, 40, 92, 48], ⟨126, true, (244629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [21, 13, 85, 39, 87, 30], ⟨369, true, (40303/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [22, 14, 86, 40, 62, 48], ⟨456, false, (53743/200000)⟩⟩]
def state19 : List Endpoint := [⟨456, false, (53743/200000)⟩, ⟨369, true, (40303/250000)⟩, ⟨126, true, (244629/1000000)⟩, ⟨36, true, (28139/200000)⟩, ⟨26, true, (145731/1000000)⟩, ⟨579, true, (6861/50000)⟩, ⟨27, true, (75129/500000)⟩, ⟨368, true, (129071/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [60, 45, 1, 41, 60], ⟨469, false, (267093/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,4, true⟩, [61, 9, 33, 25, 43, 66], ⟨247, false, (109377/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [62, 10, 34, 26, 62], ⟨347, false, (130569/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 8, 35, 36, 23, 28, 101], ⟨17, true, (25701/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [61, 9, 36, 37, 62, 60], ⟨378, false, (117011/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 1,9, true⟩, [0, 85, 12, 92, 44, 86, 41], ⟨169, true, (109823/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [5, 85, 14, 21, 54, 10, 50], ⟨27, true, (38419/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 86, 15, 22, 102, 9, 47], ⟨127, true, (233817/1000000)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (233817/1000000)⟩, ⟨27, true, (38419/250000)⟩, ⟨169, true, (109823/1000000)⟩, ⟨378, false, (117011/250000)⟩, ⟨17, true, (25701/125000)⟩, ⟨347, false, (130569/250000)⟩, ⟨247, false, (109377/200000)⟩, ⟨469, false, (267093/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [7, 87, 16, 23, 99, 43, 47], ⟨137, true, (238951/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,5, true⟩, [8, 88, 17, 24, 9, 64], ⟨457, false, (119049/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [62, 39, 29, 40, 111, 30, 13], ⟨37, true, (136207/500000)⟩⟩, ⟨.polynomial 78, [31, 78], ⟨39, true, (344129/1000000)⟩⟩, ⟨.polynomial 50, [16, 112, 106], ⟨24, true, (331731/1000000)⟩⟩, ⟨.polynomial 52, [47, 41, 21], ⟨49, true, (57647/125000)⟩⟩, ⟨.polynomial 53, [113, 10, 44], ⟨15, true, (400279/1000000)⟩⟩, ⟨.polynomial 54, [109, 107, 28], ⟨245, true, (39733/125000)⟩⟩]
def state21 : List Endpoint := [⟨245, true, (39733/125000)⟩, ⟨15, true, (400279/1000000)⟩, ⟨49, true, (57647/125000)⟩, ⟨24, true, (331731/1000000)⟩, ⟨39, true, (344129/1000000)⟩, ⟨37, true, (136207/500000)⟩, ⟨457, false, (119049/500000)⟩, ⟨137, true, (238951/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [33, 8, 99], ⟨124, true, (697183/1000000)⟩⟩, ⟨.polynomial 56, [48, 44, 22], ⟨259, true, (463753/1000000)⟩⟩, ⟨.polynomial 57, [59, 105, 33], ⟨347, true, (86721/250000)⟩⟩, ⟨.polynomial 79, [52, 51, 24], ⟨359, true, (258103/500000)⟩⟩, ⟨.polynomial 58, [107, 27, 100], ⟨378, true, (315071/1000000)⟩⟩, ⟨.polynomial 59, [28, 22, 99], ⟨389, true, (383283/1000000)⟩⟩, ⟨.polynomial 60, [37, 30, 101], ⟨469, true, (346561/1000000)⟩⟩, ⟨.polynomial 61, [32, 31, 100], ⟨489, true, (102203/250000)⟩⟩]
def state22 : List Endpoint := [⟨489, true, (102203/250000)⟩, ⟨469, true, (346561/1000000)⟩, ⟨389, true, (383283/1000000)⟩, ⟨378, true, (315071/1000000)⟩, ⟨359, true, (258103/500000)⟩, ⟨347, true, (86721/250000)⟩, ⟨259, true, (463753/1000000)⟩, ⟨124, true, (697183/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨489, true, (102203/250000)⟩, ⟨469, true, (346561/1000000)⟩, ⟨389, true, (383283/1000000)⟩, ⟨378, true, (315071/1000000)⟩, ⟨359, true, (258103/500000)⟩, ⟨347, true, (86721/250000)⟩, ⟨259, true, (463753/1000000)⟩, ⟨124, true, (697183/1000000)⟩, ⟨245, true, (39733/125000)⟩, ⟨15, true, (400279/1000000)⟩, ⟨49, true, (57647/125000)⟩, ⟨24, true, (331731/1000000)⟩, ⟨39, true, (344129/1000000)⟩, ⟨37, true, (136207/500000)⟩, ⟨457, false, (119049/500000)⟩, ⟨137, true, (238951/1000000)⟩, ⟨127, true, (233817/1000000)⟩, ⟨27, true, (38419/250000)⟩, ⟨169, true, (109823/1000000)⟩, ⟨17, true, (25701/125000)⟩, ⟨347, false, (130569/250000)⟩, ⟨247, false, (109377/200000)⟩, ⟨469, false, (267093/500000)⟩, ⟨456, false, (53743/200000)⟩, ⟨126, true, (244629/1000000)⟩, ⟨26, true, (145731/1000000)⟩, ⟨579, true, (6861/50000)⟩, ⟨379, false, (78647/250000)⟩, ⟨279, false, (92927/250000)⟩, ⟨127, false, (413129/1000000)⟩, ⟨269, false, (222187/500000)⟩, ⟨247, true, (185183/500000)⟩, ⟨236, true, (24263/250000)⟩, ⟨567, true, (26443/250000)⟩, ⟨13, true, (365939/1000000)⟩, ⟨358, true, (34739/200000)⟩, ⟨279, true, (22901/125000)⟩, ⟨79, true, (45629/250000)⟩, ⟨167, true, (111291/1000000)⟩, ⟨149, true, (20397/200000)⟩, ⟨578, true, (8761/50000)⟩, ⟨129, true, (12253/125000)⟩, ⟨346, true, (117053/1000000)⟩, ⟨234, true, (115267/1000000)⟩, ⟨489, false, (43205365309/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (9061784762071/13805000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (357947/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (392931/2008000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51185185607/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69741323/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (642053/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (642053/1000000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 28, 29, 34, 35, 36, 38, 41, 42, 43, 44, 45, 51, 52, 53, 61, 62, 64, 65, 66, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 62, [33, 26, 68], ⟨569, true, (41999/125000)⟩⟩, ⟨.polynomial 63, [41, 27, 67], ⟨589, true, (1267/3125)⟩⟩, ⟨.polynomial 64, [13, 43, 93, 84, 57], ⟨29, true, (6921/62500)⟩⟩, ⟨.polynomial 65, [95, 83, 37, 46, 67], ⟨123, true, (32559/250000)⟩⟩, ⟨.polynomial 3, [96, 82, 16, 47, 68], ⟨239, true, (1987/15625)⟩⟩, ⟨.polynomial 66, [97, 40, 94, 89, 67], ⟨235, true, (68259/500000)⟩⟩, ⟨.polynomial 4, [96, 82, 19, 48, 26], ⟨36, true, (14233/100000)⟩⟩, ⟨.polynomial 5, [91, 85, 2, 86, 53], ⟨234, true, (58171/500000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (58171/500000)⟩, ⟨36, true, (14233/100000)⟩, ⟨235, true, (68259/500000)⟩, ⟨239, true, (1987/15625)⟩, ⟨123, true, (32559/250000)⟩, ⟨29, true, (6921/62500)⟩, ⟨589, true, (1267/3125)⟩, ⟨569, true, (41999/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [0, 9, 91, 86, 62], ⟨346, true, (119637/1000000)⟩⟩, ⟨.polynomial 7, [1, 9, 91, 88, 58], ⟨248, true, (68991/500000)⟩⟩, ⟨.polynomial 80, [99, 36, 97, 14, 67], ⟨357, true, (20623/100000)⟩⟩, ⟨.polynomial 10, [102, 50, 97, 18, 72], ⟨129, true, (98703/1000000)⟩⟩, ⟨.polynomial 69, [46, 83, 98, 89, 71], ⟨139, true, (142037/1000000)⟩⟩, ⟨.polynomial 70, [96, 12, 94, 14, 36], ⟨269, true, (9449/40000)⟩⟩, ⟨.polynomial 70, [97, 13, 95, 15, 44], ⟨456, true, (71423/500000)⟩⟩, ⟨.polynomial 81, [46, 85, 51, 87, 44], ⟨479, true, (24923/200000)⟩⟩]
def state24 : List Endpoint := [⟨479, true, (24923/200000)⟩, ⟨456, true, (71423/500000)⟩, ⟨269, true, (9449/40000)⟩, ⟨139, true, (142037/1000000)⟩, ⟨129, true, (98703/1000000)⟩, ⟨357, true, (20623/100000)⟩, ⟨248, true, (68991/500000)⟩, ⟨346, true, (119637/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [21, 84, 92, 0, 43], ⟨467, true, (69693/500000)⟩⟩, ⟨.polynomial 13, [22, 83, 20, 1, 44], ⟨478, true, (227353/1000000)⟩⟩, ⟨.polynomial 14, [7, 84, 21, 44, 45], ⟨578, true, (198397/1000000)⟩⟩, ⟨.polynomial 82, [34, 85, 22, 89, 46], ⟨178, true, (81891/500000)⟩⟩, ⟨.polynomial 16, [98, 91, 7, 93, 67], ⟨149, true, (103257/1000000)⟩⟩, ⟨.polynomial 83, [29, 58, 94, 38, 103, 108, 74], ⟨47, true, (181741/1000000)⟩⟩, ⟨.polynomial 20, [60, 14, 98, 29, 37, 105, 43], ⟨136, true, (45717/250000)⟩⟩, ⟨.polynomial 72, [90, 31, 21, 106, 22, 13, 77], ⟨568, true, (129639/1000000)⟩⟩]
def state25 : List Endpoint := [⟨568, true, (129639/1000000)⟩, ⟨136, true, (45717/250000)⟩, ⟨47, true, (181741/1000000)⟩, ⟨149, true, (103257/1000000)⟩, ⟨178, true, (81891/500000)⟩, ⟨578, true, (198397/1000000)⟩, ⟨478, true, (227353/1000000)⟩, ⟨467, true, (69693/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 84, [103, 10, 24, 56, 26, 107, 73], ⟨268, true, (119749/1000000)⟩⟩, ⟨.polynomial 24, [114, 97, 112, 105, 38, 100, 86], ⟨357, true, (104847/500000)⟩⟩, ⟨.polynomial 26, [29, 5, 92, 106, 28, 98, 71], ⟨379, true, (88129/500000)⟩⟩, ⟨.polynomial 73, [38, 26, 37, 108, 24, 12, 81], ⟨56, true, (6067/31250)⟩⟩, ⟨.polynomial 74, [39, 54, 110, 115, 25, 102, 88], ⟨257, true, (29629/200000)⟩⟩, ⟨.polynomial 75, [37, 99, 102, 45, 35, 101, 83], ⟨157, true, (53871/500000)⟩⟩, ⟨.polynomial 29, [110, 98, 9, 106, 17, 13, 79], ⟨167, true, (115629/1000000)⟩⟩, ⟨.polynomial 85, [38, 99, 103, 17, 62, 49, 53], ⟨127, true, (119323/500000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (119323/500000)⟩, ⟨167, true, (115629/1000000)⟩, ⟨157, true, (53871/500000)⟩, ⟨257, true, (29629/200000)⟩, ⟨56, true, (6067/31250)⟩, ⟨379, true, (88129/500000)⟩, ⟨357, true, (104847/500000)⟩, ⟨268, true, (119749/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨127, true, (119323/500000)⟩, ⟨167, true, (115629/1000000)⟩, ⟨157, true, (53871/500000)⟩, ⟨257, true, (29629/200000)⟩, ⟨56, true, (6067/31250)⟩, ⟨379, true, (88129/500000)⟩, ⟨357, true, (104847/500000)⟩, ⟨268, true, (119749/1000000)⟩, ⟨568, true, (129639/1000000)⟩, ⟨136, true, (45717/250000)⟩, ⟨47, true, (181741/1000000)⟩, ⟨149, true, (103257/1000000)⟩, ⟨178, true, (81891/500000)⟩, ⟨578, true, (198397/1000000)⟩, ⟨478, true, (227353/1000000)⟩, ⟨467, true, (69693/500000)⟩, ⟨479, true, (24923/200000)⟩, ⟨269, true, (9449/40000)⟩, ⟨139, true, (142037/1000000)⟩, ⟨129, true, (98703/1000000)⟩, ⟨346, true, (119637/1000000)⟩, ⟨234, true, (58171/500000)⟩, ⟨36, true, (14233/100000)⟩, ⟨235, true, (68259/500000)⟩, ⟨239, true, (1987/15625)⟩, ⟨123, true, (32559/250000)⟩, ⟨29, true, (6921/62500)⟩, ⟨378, true, (315071/1000000)⟩, ⟨245, true, (39733/125000)⟩, ⟨15, true, (400279/1000000)⟩, ⟨24, true, (331731/1000000)⟩, ⟨457, false, (119049/500000)⟩, ⟨137, true, (238951/1000000)⟩, ⟨17, true, (25701/125000)⟩, ⟨456, false, (53743/200000)⟩, ⟨126, true, (244629/1000000)⟩, ⟨26, true, (145731/1000000)⟩, ⟨579, true, (6861/50000)⟩, ⟨279, false, (92927/250000)⟩, ⟨247, true, (185183/500000)⟩, ⟨13, true, (365939/1000000)⟩, ⟨489, false, (43205365309/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (9061784762071/13805000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (357947/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (392931/2008000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51185185607/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (642053/1000000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 35, 40, 41, 43, 46, 47, 51, 55, 56, 57, 58, 60, 63, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [82, 66, 29, 5, 40, 37, 45], ⟨79, true, (51477/250000)⟩⟩, ⟨.polynomial 76, [29, 65, 76, 17, 77, 38, 39], ⟨456, true, (72519/500000)⟩⟩, ⟨.polynomial 76, [30, 66, 77, 18, 78, 39, 36], ⟨279, true, (50157/250000)⟩⟩, ⟨.polynomial 36, [13, 36, 71], ⟨14, true, (480349/1000000)⟩⟩, ⟨.polynomial 86, [14, 3, 20], ⟨49, true, (64033/125000)⟩⟩, ⟨.polynomial 37, [85, 38, 7], ⟨15, true, (8127/20000)⟩⟩, ⟨.polynomial 39, [82, 81, 4], ⟨245, true, (165519/500000)⟩⟩, ⟨.polynomial 87, [46, 7, 75], ⟨124, true, (175503/250000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (175503/250000)⟩, ⟨245, true, (165519/500000)⟩, ⟨15, true, (8127/20000)⟩, ⟨49, true, (64033/125000)⟩, ⟨14, true, (480349/1000000)⟩, ⟨279, true, (50157/250000)⟩, ⟨456, true, (72519/500000)⟩, ⟨79, true, (51477/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 87, [60, 8, 76], ⟨247, false, (544849/1000000)⟩⟩, ⟨.polynomial 88, [48, 6, 25], ⟨249, true, (695609/1000000)⟩⟩, ⟨.polynomial 40, [30, 81, 25], ⟨347, true, (352023/1000000)⟩⟩, ⟨.polynomial 41, [57, 16, 27], ⟨347, false, (255789/500000)⟩⟩, ⟨.polynomial 42, [18, 17, 49], ⟨359, true, (130793/250000)⟩⟩, ⟨.polynomial 43, [81, 28, 14], ⟨146, true, (69603/200000)⟩⟩, ⟨.polynomial 44, [82, 28, 26], ⟨148, true, (96827/200000)⟩⟩, ⟨.polynomial 45, [30, 31, 79], ⟨469, true, (357001/1000000)⟩⟩]
def state28 : List Endpoint := [⟨469, true, (357001/1000000)⟩, ⟨148, true, (96827/200000)⟩, ⟨146, true, (69603/200000)⟩, ⟨359, true, (130793/250000)⟩, ⟨347, false, (255789/500000)⟩, ⟨347, true, (352023/1000000)⟩, ⟨249, true, (695609/1000000)⟩, ⟨247, false, (544849/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 89, [30, 32, 78], ⟨489, true, (55621/125000)⟩⟩, ⟨.polynomial 48, [11], ⟨13, true, (8127/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [78, 38, 99, 40, 98, 24, 88], ⟨567, true, (106243/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 21, 52, 99, 49, 12, 11], ⟨247, true, (15337/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [75, 28, 98, 24, 105, 43, 97], ⟨236, true, (97617/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [75, 58, 20, 101, 57, 96, 38], ⟨267, true, (24829/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [76, 59, 21, 102, 103, 20, 6], ⟨467, true, (29287/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [75, 9, 58, 99, 75], ⟨126, false, (10887/25000)⟩⟩]
def state29 : List Endpoint := [⟨126, false, (10887/25000)⟩, ⟨467, true, (29287/200000)⟩, ⟨267, true, (24829/200000)⟩, ⟨236, true, (97617/1000000)⟩, ⟨247, true, (15337/40000)⟩, ⟨567, true, (106243/1000000)⟩, ⟨13, true, (8127/20000)⟩, ⟨489, true, (55621/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [76, 10, 59, 100, 75, 43], ⟨269, false, (425007/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [77, 93, 25, 5, 86, 83], ⟨17, false, (389683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [78, 94, 26, 6, 78], ⟨127, false, (40007/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [79, 95, 27, 7, 78, 46], ⟨279, false, (89223/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [80, 96, 28, 8, 52, 74, 46], ⟨379, false, (29521/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [20, 6, 7, 105, 106, 102, 56], ⟨368, true, (26181/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [81, 14, 47, 106, 51, 102], ⟨346, true, (121023/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [79, 99, 63, 20, 116, 61, 115], ⟨27, true, (158083/1000000)⟩⟩]
def state30 : List Endpoint := [⟨27, true, (158083/1000000)⟩, ⟨346, true, (121023/1000000)⟩, ⟨368, true, (26181/200000)⟩, ⟨379, false, (29521/100000)⟩, ⟨279, false, (89223/250000)⟩, ⟨127, false, (40007/100000)⟩, ⟨17, false, (389683/1000000)⟩, ⟨269, false, (425007/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [80, 100, 64, 21, 53, 84], ⟨247, false, (532199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [81, 101, 65, 22, 20, 102, 100], ⟨579, true, (138643/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [22, 11, 105, 3, 119, 64, 2], ⟨26, true, (30359/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [23, 12, 106, 4, 60, 27, 35], ⟨126, true, (10393/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [24, 13, 107, 5, 60, 26, 33], ⟨269, true, (247883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [25, 14, 108, 6, 109, 42], ⟨369, true, (167859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [26, 15, 109, 7, 87, 69], ⟨456, false, (66131/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [85, 23, 1, 8, 85], ⟨469, false, (523569/1000000)⟩⟩]
def state31 : List Endpoint := [⟨469, false, (523569/1000000)⟩, ⟨456, false, (66131/250000)⟩, ⟨369, true, (167859/1000000)⟩, ⟨269, true, (247883/1000000)⟩, ⟨126, true, (10393/40000)⟩, ⟨26, true, (30359/200000)⟩, ⟨579, true, (138643/1000000)⟩, ⟨247, false, (532199/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨469, false, (523569/1000000)⟩, ⟨456, false, (66131/250000)⟩, ⟨369, true, (167859/1000000)⟩, ⟨269, true, (247883/1000000)⟩, ⟨126, true, (10393/40000)⟩, ⟨26, true, (30359/200000)⟩, ⟨579, true, (138643/1000000)⟩, ⟨247, false, (532199/1000000)⟩, ⟨346, true, (121023/1000000)⟩, ⟨368, true, (26181/200000)⟩, ⟨379, false, (29521/100000)⟩, ⟨279, false, (89223/250000)⟩, ⟨127, false, (40007/100000)⟩, ⟨17, false, (389683/1000000)⟩, ⟨269, false, (425007/1000000)⟩, ⟨126, false, (10887/25000)⟩, ⟨467, true, (29287/200000)⟩, ⟨267, true, (24829/200000)⟩, ⟨236, true, (97617/1000000)⟩, ⟨247, true, (15337/40000)⟩, ⟨567, true, (106243/1000000)⟩, ⟨13, true, (8127/20000)⟩, ⟨489, true, (55621/125000)⟩, ⟨148, true, (96827/200000)⟩, ⟨347, false, (255789/500000)⟩, ⟨347, true, (352023/1000000)⟩, ⟨124, true, (175503/250000)⟩, ⟨245, true, (165519/500000)⟩, ⟨49, true, (64033/125000)⟩, ⟨14, true, (480349/1000000)⟩, ⟨279, true, (50157/250000)⟩, ⟨79, true, (51477/250000)⟩, ⟨167, true, (115629/1000000)⟩, ⟨157, true, (53871/500000)⟩, ⟨257, true, (29629/200000)⟩, ⟨379, true, (88129/500000)⟩, ⟨357, true, (104847/500000)⟩, ⟨268, true, (119749/1000000)⟩, ⟨136, true, (45717/250000)⟩, ⟨149, true, (103257/1000000)⟩, ⟨578, true, (198397/1000000)⟩, ⟨479, true, (24923/200000)⟩, ⟨139, true, (142037/1000000)⟩, ⟨129, true, (98703/1000000)⟩, ⟨234, true, (58171/500000)⟩, ⟨123, true, (32559/250000)⟩, ⟨29, true, (6921/62500)⟩, ⟨24, true, (331731/1000000)⟩, ⟨489, false, (43205365309/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (9061784762071/13805000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (357947/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (392931/2008000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51185185607/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (642053/1000000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 32, 33, 35, 36, 37, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 56, 58, 59, 61, 65, 66, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [53, 41, 35, 25, 21, 29, 86], ⟨17, true, (28137/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [1, 72, 42, 17, 48, 6, 47], ⟨27, true, (159763/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 73, 43, 18, 28, 6, 45], ⟨127, true, (48843/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 74, 44, 19, 84, 41, 45], ⟨137, true, (124899/500000)⟩⟩, ⟨.polynomial 78, [25, 64], ⟨39, true, (95533/250000)⟩⟩, ⟨.polynomial 50, [10, 93, 88], ⟨24, true, (67559/200000)⟩⟩, ⟨.polynomial 53, [93, 5, 39], ⟨15, true, (212919/500000)⟩⟩, ⟨.polynomial 55, [26, 4, 82], ⟨124, true, (2252/3125)⟩⟩]
def state32 : List Endpoint := [⟨124, true, (2252/3125)⟩, ⟨15, true, (212919/500000)⟩, ⟨24, true, (67559/200000)⟩, ⟨39, true, (95533/250000)⟩, ⟨137, true, (124899/500000)⟩, ⟨127, true, (48843/200000)⟩, ⟨27, true, (159763/1000000)⟩, ⟨17, true, (28137/125000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 90, [27, 38, 49], ⟨249, true, (177167/250000)⟩⟩, ⟨.polynomial 91, [43, 6, 42], ⟨125, true, (250051/500000)⟩⟩, ⟨.polynomial 56, [44, 40, 16], ⟨259, true, (60927/125000)⟩⟩, ⟨.polynomial 92, [48, 14, 81], ⟨289, true, (57579/125000)⟩⟩, ⟨.polynomial 93, [37, 8, 87], ⟨134, true, (694821/1000000)⟩⟩, ⟨.polynomial 57, [21, 91, 29], ⟨347, true, (180229/500000)⟩⟩, ⟨.polynomial 58, [92, 23, 86], ⟨378, true, (63381/200000)⟩⟩, ⟨.polynomial 59, [24, 17, 85], ⟨389, true, (97941/250000)⟩⟩]
def state33 : List Endpoint := [⟨389, true, (97941/250000)⟩, ⟨378, true, (63381/200000)⟩, ⟨347, true, (180229/500000)⟩, ⟨134, true, (694821/1000000)⟩, ⟨289, true, (57579/125000)⟩, ⟨259, true, (60927/125000)⟩, ⟨125, true, (250051/500000)⟩, ⟨249, true, (177167/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 60, [32, 57, 87], ⟨469, true, (7281/20000)⟩⟩, ⟨.polynomial 62, [37, 23, 88], ⟨569, true, (168943/500000)⟩⟩, ⟨.polynomial 63, [58, 24, 87], ⟨589, true, (10751/25000)⟩⟩, ⟨.polynomial 64, [13, 62, 110, 10, 78], ⟨29, true, (7077/62500)⟩⟩, ⟨.polynomial 94, [65, 102, 38, 10, 35], ⟨235, true, (27983/200000)⟩⟩, ⟨.polynomial 65, [113, 8, 42, 65, 88], ⟨123, true, (68273/500000)⟩⟩, ⟨.polynomial 3, [114, 101, 17, 66, 89], ⟨239, true, (26603/200000)⟩⟩, ⟨.polynomial 5, [107, 102, 0, 103, 73], ⟨234, true, (11717/100000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (11717/100000)⟩, ⟨239, true, (26603/200000)⟩, ⟨123, true, (68273/500000)⟩, ⟨235, true, (27983/200000)⟩, ⟨29, true, (7077/62500)⟩, ⟨589, true, (10751/25000)⟩, ⟨569, true, (168943/500000)⟩, ⟨469, true, (7281/20000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 68, [0, 7, 107, 103, 82], ⟨346, true, (61151/500000)⟩⟩, ⟨.polynomial 7, [1, 47, 16, 105, 78], ⟨248, true, (36323/250000)⟩⟩, ⟨.polynomial 10, [117, 65, 112, 18, 91], ⟨129, true, (101757/1000000)⟩⟩, ⟨.polynomial 95, [48, 100, 113, 23, 40], ⟨139, true, (156593/1000000)⟩⟩, ⟨.polynomial 70, [111, 10, 110, 11, 42], ⟨456, true, (153597/1000000)⟩⟩, ⟨.polynomial 81, [48, 102, 59, 104, 41], ⟨479, true, (16971/125000)⟩⟩, ⟨.polynomial 12, [16, 101, 108, 0, 40], ⟨467, true, (78163/500000)⟩⟩, ⟨.polynomial 13, [17, 100, 16, 1, 41], ⟨478, true, (2593/10000)⟩⟩]
def state35 : List Endpoint := [⟨478, true, (2593/10000)⟩, ⟨467, true, (78163/500000)⟩, ⟨479, true, (16971/125000)⟩, ⟨456, true, (153597/1000000)⟩, ⟨139, true, (156593/1000000)⟩, ⟨129, true, (101757/1000000)⟩, ⟨248, true, (36323/250000)⟩, ⟨346, true, (61151/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨478, true, (2593/10000)⟩, ⟨467, true, (78163/500000)⟩, ⟨479, true, (16971/125000)⟩, ⟨456, true, (153597/1000000)⟩, ⟨139, true, (156593/1000000)⟩, ⟨129, true, (101757/1000000)⟩, ⟨248, true, (36323/250000)⟩, ⟨346, true, (61151/500000)⟩, ⟨234, true, (11717/100000)⟩, ⟨239, true, (26603/200000)⟩, ⟨123, true, (68273/500000)⟩, ⟨235, true, (27983/200000)⟩, ⟨29, true, (7077/62500)⟩, ⟨589, true, (10751/25000)⟩, ⟨569, true, (168943/500000)⟩, ⟨389, true, (97941/250000)⟩, ⟨378, true, (63381/200000)⟩, ⟨347, true, (180229/500000)⟩, ⟨134, true, (694821/1000000)⟩, ⟨289, true, (57579/125000)⟩, ⟨259, true, (60927/125000)⟩, ⟨249, true, (177167/250000)⟩, ⟨124, true, (2252/3125)⟩, ⟨15, true, (212919/500000)⟩, ⟨24, true, (67559/200000)⟩, ⟨137, true, (124899/500000)⟩, ⟨27, true, (159763/1000000)⟩, ⟨17, true, (28137/125000)⟩, ⟨456, false, (66131/250000)⟩, ⟨269, true, (247883/1000000)⟩, ⟨126, true, (10393/40000)⟩, ⟨26, true, (30359/200000)⟩, ⟨579, true, (138643/1000000)⟩, ⟨247, false, (532199/1000000)⟩, ⟨379, false, (29521/100000)⟩, ⟨279, false, (89223/250000)⟩, ⟨127, false, (40007/100000)⟩, ⟨267, true, (24829/200000)⟩, ⟨236, true, (97617/1000000)⟩, ⟨247, true, (15337/40000)⟩, ⟨13, true, (8127/20000)⟩, ⟨148, true, (96827/200000)⟩, ⟨347, false, (255789/500000)⟩, ⟨245, true, (165519/500000)⟩, ⟨49, true, (64033/125000)⟩, ⟨79, true, (51477/250000)⟩, ⟨167, true, (115629/1000000)⟩, ⟨379, true, (88129/500000)⟩, ⟨357, true, (104847/500000)⟩, ⟨489, false, (43205365309/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (357947/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51185185607/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (642053/1000000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 30, 31, 33, 35, 36, 37, 38, 39, 42, 43, 44, 49, 50, 51, 53, 55, 56, 59, 60, 63, 64, 67, 68, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 96, [48, 70, 77, 32, 34], ⟨567, true, (13717/125000)⟩⟩, ⟨.polynomial 14, [49, 69, 17, 33, 35], ⟨578, true, (214891/1000000)⟩⟩, ⟨.polynomial 82, [27, 70, 18, 74, 36], ⟨178, true, (5579/31250)⟩⟩, ⟨.polynomial 16, [81, 76, 7, 78, 54], ⟨149, true, (52527/500000)⟩⟩, ⟨.polynomial 18, [8, 72, 19, 76, 38], ⟨189, true, (43187/250000)⟩⟩, ⟨.polynomial 83, [48, 50, 80, 31, 26, 90, 62], ⟨47, true, (197781/1000000)⟩⟩, ⟨.polynomial 97, [46, 45, 31, 30, 33, 14, 65], ⟨37, true, (7603/25000)⟩⟩, ⟨.polynomial 20, [53, 15, 84, 29, 32, 88, 40], ⟨136, true, (195037/1000000)⟩⟩]
def state36 : List Endpoint := [⟨136, true, (195037/1000000)⟩, ⟨37, true, (7603/25000)⟩, ⟨47, true, (197781/1000000)⟩, ⟨189, true, (43187/250000)⟩, ⟨149, true, (52527/500000)⟩, ⟨178, true, (5579/31250)⟩, ⟨578, true, (214891/1000000)⟩, ⟨567, true, (13717/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 21, [85, 29, 78, 16, 55, 89, 41], ⟨369, true, (21889/125000)⟩⟩, ⟨.polynomial 72, [78, 52, 22, 90, 23, 15, 67], ⟨568, true, (136763/1000000)⟩⟩, ⟨.polynomial 98, [10, 20, 26, 32, 64, 46, 52], ⟨128, true, (304841/1000000)⟩⟩, ⟨.polynomial 99, [11, 49, 27, 92, 90, 48, 53], ⟨268, true, (129657/1000000)⟩⟩, ⟨.polynomial 100, [34, 59, 86, 21, 51, 16, 65], ⟨127, true, (61367/250000)⟩⟩, ⟨.polynomial 26, [29, 9, 81, 31, 28, 87, 63], ⟨379, true, (35683/200000)⟩⟩, ⟨.polynomial 101, [101, 16, 99, 92, 7, 89, 77], ⟨357, true, (110773/500000)⟩⟩, ⟨.polynomial 73, [39, 29, 59, 95, 27, 18, 73], ⟨56, true, (40883/200000)⟩⟩]
def state37 : List Endpoint := [⟨56, true, (40883/200000)⟩, ⟨357, true, (110773/500000)⟩, ⟨379, true, (35683/200000)⟩, ⟨127, true, (61367/250000)⟩, ⟨268, true, (129657/1000000)⟩, ⟨128, true, (304841/1000000)⟩, ⟨568, true, (136763/1000000)⟩, ⟨369, true, (21889/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 74, [40, 48, 37, 101, 28, 92, 79], ⟨257, true, (6069/40000)⟩⟩, ⟨.polynomial 75, [60, 89, 92, 4, 37, 91, 75], ⟨157, true, (56443/500000)⟩⟩, ⟨.polynomial 29, [36, 88, 14, 95, 22, 19, 71], ⟨167, true, (121691/1000000)⟩⟩, ⟨.polynomial 31, [106, 91, 42, 5, 59, 51, 71], ⟨79, true, (109541/500000)⟩⟩, ⟨.polynomial 76, [63, 90, 100, 22, 101, 52, 55], ⟨456, true, (157769/1000000)⟩⟩, ⟨.polynomial 76, [64, 91, 101, 23, 102, 53, 49], ⟨279, true, (10643/50000)⟩⟩, ⟨.polynomial 33, [44, 90, 96, 41, 61, 17, 71], ⟨127, true, (32097/125000)⟩⟩, ⟨.polynomial 36, [17, 50, 97], ⟨14, true, (515877/1000000)⟩⟩]
def state38 : List Endpoint := [⟨14, true, (515877/1000000)⟩, ⟨127, true, (32097/125000)⟩, ⟨279, true, (10643/50000)⟩, ⟨456, true, (157769/1000000)⟩, ⟨79, true, (109541/500000)⟩, ⟨167, true, (121691/1000000)⟩, ⟨157, true, (56443/500000)⟩, ⟨257, true, (6069/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨14, true, (515877/1000000)⟩, ⟨127, true, (32097/125000)⟩, ⟨279, true, (10643/50000)⟩, ⟨456, true, (157769/1000000)⟩, ⟨79, true, (109541/500000)⟩, ⟨167, true, (121691/1000000)⟩, ⟨157, true, (56443/500000)⟩, ⟨257, true, (6069/40000)⟩, ⟨56, true, (40883/200000)⟩, ⟨357, true, (110773/500000)⟩, ⟨379, true, (35683/200000)⟩, ⟨268, true, (129657/1000000)⟩, ⟨128, true, (304841/1000000)⟩, ⟨568, true, (136763/1000000)⟩, ⟨369, true, (21889/125000)⟩, ⟨136, true, (195037/1000000)⟩, ⟨47, true, (197781/1000000)⟩, ⟨178, true, (5579/31250)⟩, ⟨578, true, (214891/1000000)⟩, ⟨567, true, (13717/125000)⟩, ⟨478, true, (2593/10000)⟩, ⟨467, true, (78163/500000)⟩, ⟨479, true, (16971/125000)⟩, ⟨139, true, (156593/1000000)⟩, ⟨129, true, (101757/1000000)⟩, ⟨346, true, (61151/500000)⟩, ⟨234, true, (11717/100000)⟩, ⟨239, true, (26603/200000)⟩, ⟨123, true, (68273/500000)⟩, ⟨235, true, (27983/200000)⟩, ⟨378, true, (63381/200000)⟩, ⟨347, true, (180229/500000)⟩, ⟨24, true, (67559/200000)⟩, ⟨137, true, (124899/500000)⟩, ⟨17, true, (28137/125000)⟩, ⟨269, true, (247883/1000000)⟩, ⟨126, true, (10393/40000)⟩, ⟨26, true, (30359/200000)⟩, ⟨579, true, (138643/1000000)⟩, ⟨247, true, (15337/40000)⟩, ⟨148, true, (96827/200000)⟩, ⟨489, false, (43205365309/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (357947/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 34, 35, 40, 41, 48, 49, 51, 53, 54, 55, 56, 63, 65, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 86, [16, 4, 22], ⟨49, true, (552631/1000000)⟩⟩, ⟨.polynomial 37, [74, 35, 7], ⟨15, true, (215491/500000)⟩⟩, ⟨.polynomial 39, [71, 70, 5], ⟨245, true, (343769/1000000)⟩⟩, ⟨.polynomial 87, [42, 4, 66], ⟨124, true, (733201/1000000)⟩⟩, ⟨.polynomial 87, [53, 5, 67], ⟨247, false, (526719/1000000)⟩⟩, ⟨.polynomial 88, [44, 7, 27], ⟨249, true, (732053/1000000)⟩⟩, ⟨.polynomial 102, [37, 39, 69], ⟨134, true, (87907/125000)⟩⟩, ⟨.polynomial 103, [53, 52, 47], ⟨138, false, (661889/1000000)⟩⟩]
def state39 : List Endpoint := [⟨138, false, (661889/1000000)⟩, ⟨134, true, (87907/125000)⟩, ⟨249, true, (732053/1000000)⟩, ⟨247, false, (526719/1000000)⟩, ⟨124, true, (733201/1000000)⟩, ⟨245, true, (343769/1000000)⟩, ⟨15, true, (215491/500000)⟩, ⟨49, true, (552631/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [33, 73, 29], ⟨347, true, (92907/250000)⟩⟩, ⟨.polynomial 41, [53, 19, 31], ⟨347, false, (124567/250000)⟩⟩, ⟨.polynomial 42, [19, 20, 48], ⟨359, true, (134651/250000)⟩⟩, ⟨.polynomial 43, [74, 32, 16], ⟨146, true, (371017/1000000)⟩⟩, ⟨.polynomial 44, [75, 32, 29], ⟨148, true, (132707/250000)⟩⟩, ⟨.polynomial 45, [34, 35, 72], ⟨469, true, (192547/500000)⟩⟩, ⟨.polynomial 89, [34, 36, 71], ⟨489, true, (122017/250000)⟩⟩, ⟨.polynomial 48, [13], ⟨13, true, (215491/500000)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (215491/500000)⟩, ⟨489, true, (122017/250000)⟩, ⟨469, true, (192547/500000)⟩, ⟨148, true, (132707/250000)⟩, ⟨146, true, (371017/1000000)⟩, ⟨359, true, (134651/250000)⟩, ⟨347, false, (124567/250000)⟩, ⟨347, true, (92907/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 49, [9], ⟨145, false, (37093/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [69, 23, 51, 90, 49, 14, 13], ⟨247, true, (395549/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 31, 89, 26, 95, 47, 88], ⟨236, true, (97977/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [69, 57, 23, 92, 56, 87, 54], ⟨267, true, (5087/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,3, true⟩, [69, 8, 56, 89, 97, 75, 74], ⟨36, false, (416297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [70, 9, 57, 90, 70], ⟨126, false, (206239/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [71, 85, 23, 4, 78, 75], ⟨17, false, (379267/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [72, 86, 24, 5, 72], ⟨127, false, (193973/500000)⟩⟩]
def state41 : List Endpoint := [⟨127, false, (193973/500000)⟩, ⟨17, false, (379267/1000000)⟩, ⟨126, false, (206239/500000)⟩, ⟨36, false, (416297/1000000)⟩, ⟨267, true, (5087/40000)⟩, ⟨236, true, (97977/1000000)⟩, ⟨247, true, (395549/1000000)⟩, ⟨145, false, (37093/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [73, 87, 25, 6, 72, 48], ⟨279, false, (42753/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [74, 88, 26, 7, 52, 69, 48], ⟨379, false, (137409/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [75, 89, 27, 8, 38, 68], ⟨178, false, (37617/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [22, 48, 7, 96, 97, 94, 57], ⟨368, true, (132533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [76, 14, 63, 97, 76], ⟨269, false, (398401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [77, 15, 64, 98, 55, 95], ⟨346, true, (31279/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [78, 16, 65, 99, 27, 94], ⟨456, true, (32181/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [77, 94, 64, 22, 108, 63, 107], ⟨27, true, (32553/200000)⟩⟩]
def state42 : List Endpoint := [⟨27, true, (32553/200000)⟩, ⟨456, true, (32181/200000)⟩, ⟨346, true, (31279/250000)⟩, ⟨269, false, (398401/1000000)⟩, ⟨368, true, (132533/1000000)⟩, ⟨178, false, (37617/125000)⟩, ⟨379, false, (137409/500000)⟩, ⟨279, false, (42753/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [78, 95, 65, 23, 79, 15], ⟨457, false, (7187/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [79, 96, 66, 24, 22, 97, 95], ⟨579, true, (3507/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [24, 55, 99, 4, 111, 66, 2], ⟨26, true, (9763/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [25, 56, 100, 5, 63, 31, 36], ⟨126, true, (278099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [26, 57, 101, 6, 63, 30, 38], ⟨269, true, (33109/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [27, 58, 102, 7, 84, 4], ⟨456, false, (129503/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [82, 24, 52, 8, 82], ⟨469, false, (512223/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [83, 61, 49, 30, 23, 39, 111], ⟨17, true, (30293/125000)⟩⟩]
def state43 : List Endpoint := [⟨17, true, (30293/125000)⟩, ⟨469, false, (512223/1000000)⟩, ⟨456, false, (129503/500000)⟩, ⟨269, true, (33109/125000)⟩, ⟨126, true, (278099/1000000)⟩, ⟨26, true, (9763/62500)⟩, ⟨579, true, (3507/25000)⟩, ⟨457, false, (7187/31250)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨17, true, (30293/125000)⟩, ⟨469, false, (512223/1000000)⟩, ⟨456, false, (129503/500000)⟩, ⟨269, true, (33109/125000)⟩, ⟨126, true, (278099/1000000)⟩, ⟨26, true, (9763/62500)⟩, ⟨579, true, (3507/25000)⟩, ⟨456, true, (32181/200000)⟩, ⟨346, true, (31279/250000)⟩, ⟨269, false, (398401/1000000)⟩, ⟨368, true, (132533/1000000)⟩, ⟨178, false, (37617/125000)⟩, ⟨379, false, (137409/500000)⟩, ⟨279, false, (42753/125000)⟩, ⟨127, false, (193973/500000)⟩, ⟨17, false, (379267/1000000)⟩, ⟨126, false, (206239/500000)⟩, ⟨36, false, (416297/1000000)⟩, ⟨236, true, (97977/1000000)⟩, ⟨247, true, (395549/1000000)⟩, ⟨13, true, (215491/500000)⟩, ⟨489, true, (122017/250000)⟩, ⟨469, true, (192547/500000)⟩, ⟨148, true, (132707/250000)⟩, ⟨347, false, (124567/250000)⟩, ⟨347, true, (92907/250000)⟩, ⟨138, false, (661889/1000000)⟩, ⟨134, true, (87907/125000)⟩, ⟨124, true, (733201/1000000)⟩, ⟨49, true, (552631/1000000)⟩, ⟨279, true, (10643/50000)⟩, ⟨79, true, (109541/500000)⟩, ⟨157, true, (56443/500000)⟩, ⟨257, true, (6069/40000)⟩, ⟨357, true, (110773/500000)⟩, ⟨379, true, (35683/200000)⟩, ⟨268, true, (129657/1000000)⟩, ⟨369, true, (21889/125000)⟩, ⟨136, true, (195037/1000000)⟩, ⟨47, true, (197781/1000000)⟩, ⟨578, true, (214891/1000000)⟩, ⟨567, true, (13717/125000)⟩, ⟨467, true, (78163/500000)⟩, ⟨479, true, (16971/125000)⟩, ⟨139, true, (156593/1000000)⟩, ⟨129, true, (101757/1000000)⟩, ⟨234, true, (11717/100000)⟩, ⟨123, true, (68273/500000)⟩, ⟨489, false, (43205365309/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 30, 31, 32, 33, 36, 39, 42, 44, 46, 47, 49, 50, 51, 54, 55, 56, 58, 59, 61, 62, 63, 64, 66, 68, 81, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,4, true⟩, [50, 43, 35, 25, 46, 53], ⟨247, false, (103593/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 64, 44, 43, 29, 5, 46], ⟨127, true, (263143/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 65, 45, 44, 29, 40, 46], ⟨137, true, (53207/200000)⟩⟩, ⟨.polynomial 50, [8, 81, 76], ⟨24, true, (5347/15625)⟩⟩, ⟨.polynomial 51, [43, 4, 71], ⟨14, true, (853/1600)⟩⟩, ⟨.polynomial 104, [82, 36, 11], ⟨59, true, (226181/500000)⟩⟩, ⟨.polynomial 54, [79, 78, 13], ⟨245, true, (69381/200000)⟩⟩, ⟨.polynomial 1, [61, 80, 11], ⟨146, false, (126349/250000)⟩⟩]
def state44 : List Endpoint := [⟨146, false, (126349/250000)⟩, ⟨245, true, (69381/200000)⟩, ⟨59, true, (226181/500000)⟩, ⟨14, true, (853/1600)⟩, ⟨24, true, (5347/15625)⟩, ⟨137, true, (53207/200000)⟩, ⟨127, true, (263143/1000000)⟩, ⟨247, false, (103593/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 55, [27, 6, 75], ⟨124, true, (187923/250000)⟩⟩, ⟨.polynomial 90, [28, 39, 52], ⟨249, true, (744177/1000000)⟩⟩, ⟨.polynomial 91, [43, 8, 42], ⟨125, true, (263877/500000)⟩⟩, ⟨.polynomial 56, [44, 41, 17], ⟨259, true, (100973/200000)⟩⟩, ⟨.polynomial 92, [48, 15, 74], ⟨289, true, (487529/1000000)⟩⟩, ⟨.polynomial 93, [38, 10, 80], ⟨134, true, (730663/1000000)⟩⟩, ⟨.polynomial 57, [22, 83, 56], ⟨347, true, (187221/500000)⟩⟩, ⟨.polynomial 79, [49, 50, 21], ⟨359, true, (540241/1000000)⟩⟩]
def state45 : List Endpoint := [⟨359, true, (540241/1000000)⟩, ⟨347, true, (187221/500000)⟩, ⟨134, true, (730663/1000000)⟩, ⟨289, true, (487529/1000000)⟩, ⟨259, true, (100973/200000)⟩, ⟨125, true, (263877/500000)⟩, ⟨249, true, (744177/1000000)⟩, ⟨124, true, (187923/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 58, [85, 26, 80], ⟨378, true, (318533/1000000)⟩⟩, ⟨.polynomial 59, [27, 54, 79], ⟨389, true, (80129/200000)⟩⟩, ⟨.polynomial 62, [59, 24, 81], ⟨569, true, (42877/125000)⟩⟩, ⟨.polynomial 63, [59, 25, 80], ⟨589, true, (448171/1000000)⟩⟩, ⟨.polynomial 94, [67, 92, 38, 9, 36], ⟨235, true, (31229/200000)⟩⟩, ⟨.polynomial 105, [101, 59, 41, 39, 38], ⟨123, true, (36251/250000)⟩⟩, ⟨.polynomial 106, [0, 93, 96, 8, 48], ⟨234, true, (123037/1000000)⟩⟩, ⟨.polynomial 107, [0, 67, 1, 93, 75], ⟨239, true, (68397/500000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (68397/500000)⟩, ⟨234, true, (123037/1000000)⟩, ⟨123, true, (36251/250000)⟩, ⟨235, true, (31229/200000)⟩, ⟨589, true, (448171/1000000)⟩, ⟨569, true, (42877/125000)⟩, ⟨389, true, (80129/200000)⟩, ⟨378, true, (318533/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 7, [1, 45, 14, 95, 74], ⟨248, true, (159097/1000000)⟩⟩, ⟨.polynomial 95, [45, 90, 101, 22, 40], ⟨139, true, (34183/200000)⟩⟩, ⟨.polynomial 108, [44, 48, 99, 63, 35], ⟨346, true, (135581/1000000)⟩⟩, ⟨.polynomial 70, [100, 8, 99, 49, 36], ⟨456, true, (33993/200000)⟩⟩, ⟨.polynomial 81, [47, 93, 58, 95, 42], ⟨479, true, (2917/20000)⟩⟩, ⟨.polynomial 12, [14, 92, 98, 0, 41], ⟨467, true, (176069/1000000)⟩⟩, ⟨.polynomial 13, [15, 91, 13, 1, 42], ⟨478, true, (295763/1000000)⟩⟩, ⟨.polynomial 82, [28, 92, 14, 96, 42], ⟨379, true, (45163/250000)⟩⟩]
def state47 : List Endpoint := [⟨379, true, (45163/250000)⟩, ⟨478, true, (295763/1000000)⟩, ⟨467, true, (176069/1000000)⟩, ⟨479, true, (2917/20000)⟩, ⟨456, true, (33993/200000)⟩, ⟨346, true, (135581/1000000)⟩, ⟨139, true, (34183/200000)⟩, ⟨248, true, (159097/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨379, true, (45163/250000)⟩, ⟨478, true, (295763/1000000)⟩, ⟨467, true, (176069/1000000)⟩, ⟨479, true, (2917/20000)⟩, ⟨456, true, (33993/200000)⟩, ⟨346, true, (135581/1000000)⟩, ⟨139, true, (34183/200000)⟩, ⟨248, true, (159097/1000000)⟩, ⟨239, true, (68397/500000)⟩, ⟨234, true, (123037/1000000)⟩, ⟨123, true, (36251/250000)⟩, ⟨235, true, (31229/200000)⟩, ⟨589, true, (448171/1000000)⟩, ⟨569, true, (42877/125000)⟩, ⟨389, true, (80129/200000)⟩, ⟨378, true, (318533/1000000)⟩, ⟨359, true, (540241/1000000)⟩, ⟨347, true, (187221/500000)⟩, ⟨134, true, (730663/1000000)⟩, ⟨289, true, (487529/1000000)⟩, ⟨259, true, (100973/200000)⟩, ⟨249, true, (744177/1000000)⟩, ⟨124, true, (187923/250000)⟩, ⟨146, false, (126349/250000)⟩, ⟨245, true, (69381/200000)⟩, ⟨59, true, (226181/500000)⟩, ⟨14, true, (853/1600)⟩, ⟨24, true, (5347/15625)⟩, ⟨137, true, (53207/200000)⟩, ⟨247, false, (103593/200000)⟩, ⟨17, true, (30293/125000)⟩, ⟨456, false, (129503/500000)⟩, ⟨269, true, (33109/125000)⟩, ⟨126, true, (278099/1000000)⟩, ⟨26, true, (9763/62500)⟩, ⟨579, true, (3507/25000)⟩, ⟨269, false, (398401/1000000)⟩, ⟨379, false, (137409/500000)⟩, ⟨279, false, (42753/125000)⟩, ⟨127, false, (193973/500000)⟩, ⟨247, true, (395549/1000000)⟩, ⟨13, true, (215491/500000)⟩, ⟨148, true, (132707/250000)⟩, ⟨347, false, (124567/250000)⟩, ⟨49, true, (552631/1000000)⟩, ⟨489, false, (43205365309/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (114566602757059/251000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 41, 44, 45, 46, 51, 52, 55, 56, 61, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 16, [66, 62, 6, 64, 46], ⟨149, true, (106823/1000000)⟩⟩, ⟨.polynomial 18, [7, 59, 15, 62, 38], ⟨189, true, (193419/1000000)⟩⟩, ⟨.polynomial 109, [43, 23, 8, 29, 73, 11, 53], ⟨39, true, (89141/200000)⟩⟩, ⟨.polynomial 21, [68, 24, 63, 12, 3, 71, 32], ⟨369, true, (188143/1000000)⟩⟩, ⟨.polynomial 72, [63, 28, 16, 72, 17, 11, 54], ⟨568, true, (146623/1000000)⟩⟩, ⟨.polynomial 110, [69, 39, 30, 73, 49, 72, 41], ⟨45, true, (135531/500000)⟩⟩, ⟨.polynomial 111, [0, 2, 10, 3, 79, 22, 53], ⟨56, true, (217853/1000000)⟩⟩, ⟨.polynomial 100, [29, 7, 70, 15, 47, 13, 54], ⟨127, true, (66503/250000)⟩⟩]
def state48 : List Endpoint := [⟨127, true, (66503/250000)⟩, ⟨56, true, (217853/1000000)⟩, ⟨45, true, (135531/500000)⟩, ⟨568, true, (146623/1000000)⟩, ⟨369, true, (188143/1000000)⟩, ⟨39, true, (89141/200000)⟩, ⟨189, true, (193419/1000000)⟩, ⟨149, true, (106823/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 112, [73, 7, 68, 26, 4, 71, 31], ⟨379, true, (18873/100000)⟩⟩, ⟨.polynomial 75, [33, 70, 73, 1, 29, 72, 59], ⟨157, true, (118601/1000000)⟩⟩, ⟨.polynomial 113, [19, 70, 31, 75, 18, 12, 57], ⟨267, true, (128913/1000000)⟩⟩, ⟨.polynomial 29, [29, 71, 10, 76, 17, 13, 58], ⟨167, true, (26581/200000)⟩⟩, ⟨.polynomial 114, [86, 73, 38, 3, 53, 15, 61], ⟨79, true, (234941/1000000)⟩⟩, ⟨.polynomial 76, [37, 73, 80, 16, 81, 48, 51], ⟨456, true, (172129/1000000)⟩⟩, ⟨.polynomial 76, [38, 74, 81, 17, 82, 49, 45], ⟨279, true, (2273/10000)⟩⟩, ⟨.polynomial 33, [37, 73, 78, 34, 55, 13, 60], ⟨127, true, (279611/1000000)⟩⟩]
def state49 : List Endpoint := [⟨127, true, (279611/1000000)⟩, ⟨279, true, (2273/10000)⟩, ⟨456, true, (172129/1000000)⟩, ⟨79, true, (234941/1000000)⟩, ⟨167, true, (26581/200000)⟩, ⟨267, true, (128913/1000000)⟩, ⟨157, true, (118601/1000000)⟩, ⟨379, true, (18873/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨127, true, (279611/1000000)⟩, ⟨279, true, (2273/10000)⟩, ⟨456, true, (172129/1000000)⟩, ⟨79, true, (234941/1000000)⟩, ⟨167, true, (26581/200000)⟩, ⟨267, true, (128913/1000000)⟩, ⟨157, true, (118601/1000000)⟩, ⟨379, true, (18873/100000)⟩, ⟨56, true, (217853/1000000)⟩, ⟨568, true, (146623/1000000)⟩, ⟨189, true, (193419/1000000)⟩, ⟨478, true, (295763/1000000)⟩, ⟨467, true, (176069/1000000)⟩, ⟨479, true, (2917/20000)⟩, ⟨346, true, (135581/1000000)⟩, ⟨139, true, (34183/200000)⟩, ⟨239, true, (68397/500000)⟩, ⟨234, true, (123037/1000000)⟩, ⟨123, true, (36251/250000)⟩, ⟨235, true, (31229/200000)⟩, ⟨378, true, (318533/1000000)⟩, ⟨347, true, (187221/500000)⟩, ⟨289, true, (487529/1000000)⟩, ⟨124, true, (187923/250000)⟩, ⟨24, true, (5347/15625)⟩, ⟨137, true, (53207/200000)⟩, ⟨17, true, (30293/125000)⟩, ⟨269, true, (33109/125000)⟩, ⟨126, true, (278099/1000000)⟩, ⟨579, true, (3507/25000)⟩, ⟨127, false, (193973/500000)⟩, ⟨247, true, (395549/1000000)⟩, ⟨148, true, (132707/250000)⟩, ⟨347, false, (124567/250000)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨348, false, (67651983/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25813258073/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 17, 18, 19, 21, 22, 24, 25, 26, 27, 31, 33, 35, 38, 43, 44, 46, 48, 49, 51, 55, 56, 58, 59, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 81, 83, 84, 85, 86, 87, 88, 91] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 33, [23, 45, 48, 22, 31, 10, 30], ⟨489, true, (12357/25000)⟩⟩, ⟨.polynomial 37, [56, 27, 7], ⟨15, true, (90789/200000)⟩⟩, ⟨.polynomial 39, [53, 52, 4], ⟨245, true, (358129/1000000)⟩⟩, ⟨.polynomial 87, [34, 3, 51], ⟨124, true, (4801/6250)⟩⟩, ⟨.polynomial 115, [55, 9, 16], ⟨247, true, (198991/500000)⟩⟩, ⟨.polynomial 88, [0, 6, 18], ⟨249, true, (192783/250000)⟩⟩, ⟨.polynomial 102, [27, 31, 54], ⟨134, true, (733477/1000000)⟩⟩, ⟨.polynomial 103, [43, 42, 39], ⟨138, false, (153799/250000)⟩⟩]
def state50 : List Endpoint := [⟨138, false, (153799/250000)⟩, ⟨134, true, (733477/1000000)⟩, ⟨249, true, (192783/250000)⟩, ⟨247, true, (198991/500000)⟩, ⟨124, true, (4801/6250)⟩, ⟨245, true, (358129/1000000)⟩, ⟨15, true, (90789/200000)⟩, ⟨489, true, (12357/25000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 40, [22, 57, 20], ⟨347, true, (8093/20000)⟩⟩, ⟨.polynomial 116, [42, 29, 20], ⟨348, true, (29007/250000)⟩⟩, ⟨.polynomial 41, [44, 17, 23], ⟨347, false, (477871/1000000)⟩⟩, ⟨.polynomial 41, [2, 18, 24], ⟨349, true, (73923/100000)⟩⟩, ⟨.polynomial 117, [47, 46, 11], ⟨389, false, (587701/1000000)⟩⟩, ⟨.polynomial 43, [61, 25, 17], ⟨146, true, (200987/500000)⟩⟩, ⟨.polynomial 45, [26, 27, 60], ⟨469, true, (414919/1000000)⟩⟩, ⟨.polynomial 48, [13], ⟨13, true, (90789/200000)⟩⟩]
def state51 : List Endpoint := [⟨13, true, (90789/200000)⟩, ⟨469, true, (414919/1000000)⟩, ⟨146, true, (200987/500000)⟩, ⟨389, false, (587701/1000000)⟩, ⟨349, true, (73923/100000)⟩, ⟨347, false, (477871/1000000)⟩, ⟨348, true, (29007/250000)⟩, ⟨347, true, (8093/20000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [56, 25, 69, 24, 72, 35, 68], ⟨236, true, (99699/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [56, 46, 20, 72, 41, 14, 11], ⟨247, true, (81663/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,3, true⟩, [56, 4, 46, 69, 74, 61, 60], ⟨36, false, (384069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,1, false⟩, [57, 5, 47, 70, 37, 55], ⟨136, false, (315019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [58, 68, 20, 2, 64, 61], ⟨17, false, (3683/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [59, 69, 21, 3, 39, 57], ⟨137, false, (179897/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [60, 70, 22, 4, 38, 56, 37], ⟨379, false, (253631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [60, 8, 50, 74, 60], ⟨269, false, (5759/15625)⟩⟩]
def state52 : List Endpoint := [⟨269, false, (5759/15625)⟩, ⟨379, false, (253631/1000000)⟩, ⟨137, false, (179897/500000)⟩, ⟨17, false, (3683/10000)⟩, ⟨136, false, (315019/1000000)⟩, ⟨36, false, (384069/1000000)⟩, ⟨247, true, (81663/200000)⟩, ⟨236, true, (99699/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨269, false, (5759/15625)⟩, ⟨379, false, (253631/1000000)⟩, ⟨137, false, (179897/500000)⟩, ⟨17, false, (3683/10000)⟩, ⟨136, false, (315019/1000000)⟩, ⟨36, false, (384069/1000000)⟩, ⟨247, true, (81663/200000)⟩, ⟨236, true, (99699/1000000)⟩, ⟨13, true, (90789/200000)⟩, ⟨469, true, (414919/1000000)⟩, ⟨146, true, (200987/500000)⟩, ⟨389, false, (587701/1000000)⟩, ⟨349, true, (73923/100000)⟩, ⟨347, false, (477871/1000000)⟩, ⟨348, true, (29007/250000)⟩, ⟨347, true, (8093/20000)⟩, ⟨138, false, (153799/250000)⟩, ⟨134, true, (733477/1000000)⟩, ⟨249, true, (192783/250000)⟩, ⟨124, true, (4801/6250)⟩, ⟨127, true, (279611/1000000)⟩, ⟨279, true, (2273/10000)⟩, ⟨167, true, (26581/200000)⟩, ⟨379, true, (18873/100000)⟩, ⟨467, true, (176069/1000000)⟩, ⟨479, true, (2917/20000)⟩, ⟨139, true, (34183/200000)⟩, ⟨239, true, (68397/500000)⟩, ⟨234, true, (123037/1000000)⟩, ⟨123, true, (36251/250000)⟩, ⟨137, true, (53207/200000)⟩, ⟨269, true, (33109/125000)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 24, 25, 28, 31, 36, 37, 39, 40, 41, 42, 49, 51, 58, 60, 61, 62, 70, 71, 72, 73, 75, 76, 78, 80] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [34, 9, 31, 40, 28, 12], ⟨346, true, (136679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [14, 25, 40, 0, 30, 20, 21], ⟨126, true, (152389/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [15, 26, 41, 1, 29, 20, 23], ⟨269, true, (28613/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [16, 27, 42, 2, 20, 33], ⟨136, true, (109417/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [17, 28, 43, 3, 16, 27], ⟨369, true, (197843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,7, false⟩, [18, 29, 44, 4, 7, 43], ⟨167, false, (2637/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,4, true⟩, [38, 15, 1, 5, 38], ⟨346, false, (199689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [39, 16, 2, 6, 39], ⟨369, false, (260853/1000000)⟩⟩]
def state53 : List Endpoint := [⟨369, false, (260853/1000000)⟩, ⟨346, false, (199689/1000000)⟩, ⟨167, false, (2637/15625)⟩, ⟨369, true, (197843/1000000)⟩, ⟨136, true, (109417/500000)⟩, ⟨269, true, (28613/100000)⟩, ⟨126, true, (152389/500000)⟩, ⟨346, true, (136679/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [40, 17, 3, 7, 40], ⟨469, false, (477929/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,6, true⟩, [0, 45, 34, 33, 49, 9], ⟨267, false, (4157/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [1, 46, 35, 34, 28, 7], ⟨279, true, (59343/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,4, true⟩, [2, 47, 36, 35, 4, 43], ⟨347, false, (2921/6250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 48, 37, 36, 29, 8, 38], ⟨137, true, (295007/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [4, 49, 38, 37, 25, 8], ⟨379, true, (102111/500000)⟩⟩, ⟨.polynomial 1, [54, 12, 24], ⟨124, true, (99969/125000)⟩⟩, ⟨.polynomial 118, [55, 12, 24], ⟨249, true, (794049/1000000)⟩⟩]
def state54 : List Endpoint := [⟨249, true, (794049/1000000)⟩, ⟨124, true, (99969/125000)⟩, ⟨379, true, (102111/500000)⟩, ⟨137, true, (295007/1000000)⟩, ⟨347, false, (2921/6250)⟩, ⟨279, true, (59343/250000)⟩, ⟨267, false, (4157/25000)⟩, ⟨469, false, (477929/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 93, [31, 3, 54], ⟨134, true, (792657/1000000)⟩⟩, ⟨.polynomial 57, [16, 56, 41], ⟨347, true, (101437/250000)⟩⟩, ⟨.polynomial 57, [6, 57, 42], ⟨346, false, (198291/1000000)⟩⟩, ⟨.polynomial 119, [1, 5, 44], ⟨349, true, (37791/50000)⟩⟩, ⟨.polynomial 119, [52, 6, 45], ⟨347, false, (462379/1000000)⟩⟩, ⟨.polynomial 105, [64, 17, 29, 28, 26], ⟨123, true, (170827/1000000)⟩⟩, ⟨.polynomial 106, [0, 36, 63, 5, 38], ⟨234, true, (30409/200000)⟩⟩, ⟨.polynomial 107, [0, 49, 1, 3, 56], ⟨239, true, (44239/250000)⟩⟩]
def state55 : List Endpoint := [⟨239, true, (44239/250000)⟩, ⟨234, true, (30409/200000)⟩, ⟨123, true, (170827/1000000)⟩, ⟨347, false, (462379/1000000)⟩, ⟨349, true, (37791/50000)⟩, ⟨346, false, (198291/1000000)⟩, ⟨347, true, (101437/250000)⟩, ⟨134, true, (792657/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 5, [65, 4, 0, 38, 35], ⟨234, true, (154539/1000000)⟩⟩, ⟨.polynomial 120, [3, 64, 32, 12, 29], ⟨237, true, (143797/1000000)⟩⟩, ⟨.polynomial 121, [9, 65, 25, 13, 5], ⟨136, true, (246633/1000000)⟩⟩, ⟨.polynomial 122, [26, 13, 7, 66, 6], ⟨369, true, (53097/250000)⟩⟩, ⟨.polynomial 95, [36, 65, 70, 15, 31], ⟨139, true, (189119/1000000)⟩⟩, ⟨.polynomial 123, [36, 39, 69, 2, 10], ⟨126, true, (317781/1000000)⟩⟩, ⟨.polynomial 108, [37, 39, 70, 2, 11], ⟨269, true, (308229/1000000)⟩⟩, ⟨.polynomial 108, [38, 40, 71, 3, 31], ⟨346, true, (2591/15625)⟩⟩]
def state56 : List Endpoint := [⟨346, true, (2591/15625)⟩, ⟨269, true, (308229/1000000)⟩, ⟨126, true, (317781/1000000)⟩, ⟨139, true, (189119/1000000)⟩, ⟨369, true, (53097/250000)⟩, ⟨136, true, (246633/1000000)⟩, ⟨237, true, (143797/1000000)⟩, ⟨234, true, (154539/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨346, true, (2591/15625)⟩, ⟨269, true, (308229/1000000)⟩, ⟨126, true, (317781/1000000)⟩, ⟨139, true, (189119/1000000)⟩, ⟨237, true, (143797/1000000)⟩, ⟨234, true, (154539/1000000)⟩, ⟨239, true, (44239/250000)⟩, ⟨347, false, (462379/1000000)⟩, ⟨349, true, (37791/50000)⟩, ⟨134, true, (792657/1000000)⟩, ⟨249, true, (794049/1000000)⟩, ⟨124, true, (99969/125000)⟩, ⟨279, true, (59343/250000)⟩, ⟨267, false, (4157/25000)⟩, ⟨469, false, (477929/1000000)⟩, ⟨369, false, (260853/1000000)⟩, ⟨167, false, (2637/15625)⟩, ⟨379, false, (253631/1000000)⟩, ⟨137, false, (179897/500000)⟩, ⟨247, true, (81663/200000)⟩, ⟨236, true, (99699/1000000)⟩, ⟨469, true, (414919/1000000)⟩, ⟨167, true, (26581/200000)⟩, ⟨349, false, (51185185607/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 6, 7, 8, 11, 12, 15, 16, 17, 21, 22, 23, 24, 26, 33, 34, 38, 39, 41, 54, 64, 67, 68, 69, 70, 71, 72] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 124, [20, 22, 2, 28, 13], ⟨136, true, (257421/1000000)⟩⟩, ⟨.polynomial 125, [21, 26, 2, 29, 14], ⟨369, true, (228153/1000000)⟩⟩, ⟨.polynomial 126, [2, 27, 30, 23, 17], ⟨467, true, (25881/125000)⟩⟩, ⟨.polynomial 127, [7, 0, 22, 31, 16], ⟨347, true, (203711/500000)⟩⟩, ⟨.polynomial 128, [8, 29, 16, 32, 17], ⟨379, true, (106593/500000)⟩⟩, ⟨.polynomial 129, [1, 31, 0, 32, 23], ⟨479, true, (32083/200000)⟩⟩, ⟨.polynomial 12, [2, 31, 34, 0, 23], ⟨467, true, (208211/1000000)⟩⟩, ⟨.polynomial 130, [34, 32, 0, 33, 23], ⟨479, true, (165983/1000000)⟩⟩]
def state57 : List Endpoint := [⟨479, true, (165983/1000000)⟩, ⟨467, true, (208211/1000000)⟩, ⟨479, true, (32083/200000)⟩, ⟨379, true, (106593/500000)⟩, ⟨347, true, (203711/500000)⟩, ⟨467, true, (25881/125000)⟩, ⟨369, true, (228153/1000000)⟩, ⟨136, true, (257421/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 131, [16, 33, 6, 0, 22], ⟨379, true, (226311/1000000)⟩⟩, ⟨.polynomial 132, [12, 34, 7, 35, 26], ⟨169, true, (76501/500000)⟩⟩, ⟨.polynomial 21, [38, 20, 35, 15, 1, 39, 25], ⟨247, true, (209439/500000)⟩⟩, ⟨.polynomial 133, [4, 14, 36, 20, 3, 10, 29], ⟨469, true, (108271/250000)⟩⟩, ⟨.polynomial 134, [41, 3, 0, 16, 22, 40, 19], ⟨269, true, (67983/200000)⟩⟩, ⟨.polynomial 113, [18, 38, 23, 41, 19, 6, 36], ⟨267, true, (38483/250000)⟩⟩, ⟨.polynomial 85, [25, 39, 41, 1, 3, 4, 28], ⟨127, true, (44483/125000)⟩⟩, ⟨.polynomial 87, [39, 0, 42], ⟨247, false, (427631/1000000)⟩⟩]
def state58 : List Endpoint := [⟨247, false, (427631/1000000)⟩, ⟨127, true, (44483/125000)⟩, ⟨267, true, (38483/250000)⟩, ⟨269, true, (67983/200000)⟩, ⟨469, true, (108271/250000)⟩, ⟨247, true, (209439/500000)⟩, ⟨169, true, (76501/500000)⟩, ⟨379, true, (226311/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨247, false, (427631/1000000)⟩, ⟨267, true, (38483/250000)⟩, ⟨467, true, (208211/1000000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 2, 9, 45] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 115, [0, 1, 2], ⟨246, false, (4093/62500)⟩⟩]
def state59 : List Endpoint := [⟨246, false, (4093/62500)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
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
  exact false_of_endpoints (index := areaIndex (2,4,6))
    (l := 4) (u := 0) (low := (93/1000)) (high := (4093/62500))
    hstate59 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmpmmpm
