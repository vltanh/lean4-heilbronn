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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpm

/-! The scalar contradiction of the CR/SH route Rppmpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmppp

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

def facts : List SFact := [Bracket.fact (6,2,9) false, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (6,8,2) false, Bracket.fact (7,4,9) true, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6756999/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((21094693026079/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((15840230607/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-3030181/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((9201579/138050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-5057997160989/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((18511/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((69406025139/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1120737585407/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (6,2,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,2,3,9⟩) ht20
      (by decide : Plucker.infer ⟨6,0,2,3,9⟩ tb20 = some (Bracket.fact (6,2,9) false))
  let tb21 := (Bracket.fact (6,2,9) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (794662671/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((26007627453/31500500000))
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26007627453/31500500000))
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
    cap_seed hs (0,3,8) true (135386599/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((135386599/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (28362381687/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((28362381687/55000000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (794662671/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-794662671/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [[(-1,[45, 127]), (-1,[457, 12]), (-1,[57, 124]), (1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(-1,[23, 136]), (-1,[13, 236]), (1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (0,1,7,6,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,0,2,6,7⟩
def clause : Clause := [[(-1,[23, 367]), (1,[36, 237]), (-1,[37, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (-1,[367, 28]), (1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨8,0,3,6,7⟩
def clause : Clause := [[(1,[38, 678]), (-1,[68, 378]), (-1,[78, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(1,[36, 247]), (-1,[367, 24]), (-1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(-1,[67, 248]), (1,[678, 24]), (-1,[78, 246]), (-1,[68, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(-1,[13, 146]), (-1,[14, 136]), (1,[16, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(1,[46, 389]), (-1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(1,[146]), (1,[468]), (-1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 1 3 4 6 7
def clause : Clause := [[(-1,[346, 127]), (-1,[467, 123]), (-1,[367, 124]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.1
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,7,6,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 48, 34], ⟨347, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [86, 75, 84, 81, 20], ⟨13, true, (109763/1000000)⟩⟩, ⟨.polynomial 2, [85, 74, 83, 76, 21], ⟨18, true, (73407/500000)⟩⟩, ⟨.polynomial 3, [83, 68, 80, 76, 14], ⟨37, true, (57377/500000)⟩⟩, ⟨.polynomial 4, [89, 62, 87, 67, 24], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [88, 61, 86, 63, 25], ⟨128, true, (9161/31250)⟩⟩, ⟨.polynomial 6, [86, 56, 84, 59, 22], ⟨358, true, (50977/500000)⟩⟩, ⟨.polynomial 7, [2, 57, 67, 59, 12], ⟨234, true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (21567/200000)⟩, ⟨358, true, (50977/500000)⟩, ⟨128, true, (9161/31250)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (57377/500000)⟩, ⟨18, true, (73407/500000)⟩, ⟨13, true, (109763/1000000)⟩, ⟨347, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 43, 65, 60, 18], ⟨346, true, (107961/1000000)⟩⟩, ⟨.polynomial 9, [1, 42, 67, 59, 16], ⟨248, true, (107961/1000000)⟩⟩, ⟨.polynomial 10, [68, 34, 4, 44, 12], ⟨127, true, (121921/1000000)⟩⟩, ⟨.polynomial 11, [63, 41, 57, 50, 17], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [64, 36, 59, 46, 14], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 13, [65, 80, 46, 92, 63, 83, 18], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 14, [57, 98, 80, 6, 91, 71, 23], ⟨36, true, (93531/1000000)⟩⟩, ⟨.polynomial 15, [85, 5, 82, 73, 12, 72, 35], ⟨168, true, (63939/500000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (63939/500000)⟩, ⟨36, true, (93531/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (121921/1000000)⟩, ⟨248, true, (107961/1000000)⟩, ⟨346, true, (107961/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [83, 71, 80, 73, 82, 6, 36], ⟨689, true, (59431/500000)⟩⟩, ⟨.polynomial 17, [42, 9, 60, 75, 63, 74, 26], ⟨136, true, (27513/200000)⟩⟩, ⟨.polynomial 18, [94, 7, 56, 101, 91, 76, 26], ⟨47, true, (112429/1000000)⟩⟩, ⟨.polynomial 19, [77, 64, 54, 80, 76, 6, 18], ⟨126, true, (29447/200000)⟩⟩, ⟨.polynomial 20, [54, 60, 44, 69, 53, 61, 24], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 21, [101, 55, 94, 73, 17, 60, 35], ⟨357, true, (170659/1000000)⟩⟩, ⟨.polynomial 22, [0, 55, 64, 61, 15, 56, 29], ⟨578, true, (52227/500000)⟩⟩, ⟨.polynomial 23, [65, 11, 63, 57, 64, 56, 30], ⟨789, true, (95159/1000000)⟩⟩]
def state2 : List Endpoint := [⟨789, true, (95159/1000000)⟩, ⟨578, true, (52227/500000)⟩, ⟨357, true, (170659/1000000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨126, true, (29447/200000)⟩, ⟨47, true, (112429/1000000)⟩, ⟨136, true, (27513/200000)⟩, ⟨689, true, (59431/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [15, 48, 69, 57, 75, 8, 29], ⟨467, true, (51931/500000)⟩⟩, ⟨.polynomial 25, [16, 47, 68, 58, 74, 9, 30], ⟨469, true, (26593/200000)⟩⟩, ⟨.polynomial 26, [106, 52, 100, 71, 24, 55, 32], ⟨67, true, (19611/200000)⟩⟩, ⟨.polynomial 27, [85, 94, 102, 81, 110, 59, 47], ⟨168, true, (71839/500000)⟩⟩, ⟨.polynomial 28, [108, 52, 102, 70, 26, 5, 34], ⟨78, true, (31739/200000)⟩⟩, ⟨.polynomial 29, [82, 52, 68, 70, 81, 57, 35], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 30, [112, 16, 87], ⟨24, true, (164839/500000)⟩⟩, ⟨.polynomial 31, [16, 98, 75], ⟨38, true, (279531/1000000)⟩⟩]
def state3 : List Endpoint := [⟨38, true, (279531/1000000)⟩, ⟨24, true, (164839/500000)⟩, ⟨479, true, (19969/200000)⟩, ⟨78, true, (31739/200000)⟩, ⟨168, true, (71839/500000)⟩, ⟨67, true, (19611/200000)⟩, ⟨469, true, (26593/200000)⟩, ⟨467, true, (51931/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨38, true, (279531/1000000)⟩, ⟨24, true, (164839/500000)⟩, ⟨479, true, (19969/200000)⟩, ⟨78, true, (31739/200000)⟩, ⟨168, true, (71839/500000)⟩, ⟨67, true, (19611/200000)⟩, ⟨469, true, (26593/200000)⟩, ⟨467, true, (51931/500000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨578, true, (52227/500000)⟩, ⟨357, true, (170659/1000000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨126, true, (29447/200000)⟩, ⟨47, true, (112429/1000000)⟩, ⟨136, true, (27513/200000)⟩, ⟨689, true, (59431/500000)⟩, ⟨36, true, (93531/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (121921/1000000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨358, true, (50977/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 55, 56, 59, 62, 63, 64, 66, 68, 69, 71, 73, 75, 76, 77, 82, 84, 85, 86, 89, 90, 91, 92, 94, 97, 99, 100, 101, 103, 105, 106, 108, 112, 113, 114, 115, 117] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [13, 69, 49], ⟨14, true, (298429/1000000)⟩⟩, ⟨.polynomial 33, [14, 67, 3], ⟨49, true, (152637/500000)⟩⟩, ⟨.polynomial 34, [7, 68, 44], ⟨69, true, (56811/200000)⟩⟩, ⟨.polynomial 35, [6, 69, 11], ⟨89, true, (173427/500000)⟩⟩, ⟨.polynomial 36, [35, 22, 53], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 37, [26, 61, 12], ⟨347, true, (304823/1000000)⟩⟩, ⟨.polynomial 38, [27, 60, 12], ⟨349, true, (166963/500000)⟩⟩, ⟨.polynomial 39, [21, 62, 11], ⟨138, true, (374243/1000000)⟩⟩]
def state4 : List Endpoint := [⟨138, true, (374243/1000000)⟩, ⟨349, true, (166963/500000)⟩, ⟨347, true, (304823/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨89, true, (173427/500000)⟩, ⟨69, true, (56811/200000)⟩, ⟨49, true, (152637/500000)⟩, ⟨14, true, (298429/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [63, 62, 23], ⟨389, true, (152431/500000)⟩⟩, ⟨.polynomial 41, [58, 20, 53], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 42, [57, 19, 54], ⟨158, true, (145227/500000)⟩⟩, ⟨.polynomial 43, [8, 50], ⟨269, true, (124233/1000000)⟩⟩, ⟨.polynomial 44, [2, 36], ⟨489, true, (97267/1000000)⟩⟩, ⟨.polynomial 45, [35], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 46, [86], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 47, [73], ⟨145, false, (153/500)⟩⟩]
def state5 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨489, true, (97267/1000000)⟩, ⟨269, true, (124233/1000000)⟩, ⟨158, true, (145227/500000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨389, true, (152431/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [57, 77, 33, 92, 55, 51], ⟨69, false, (16557/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 78, 34, 93, 17, 81, 74], ⟨368, true, (118141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [58, 78, 85, 94, 91, 81, 69], ⟨456, true, (14969/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [59, 79, 86, 95, 18, 81, 9], ⟨146, true, (369837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [60, 80, 87, 96, 89, 40, 64], ⟨167, true, (19643/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,1, false⟩, [58, 3, 88, 37, 6, 50], ⟨136, false, (71759/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [59, 4, 89, 38, 20, 15, 9], ⟨469, true, (18363/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [60, 5, 90, 39, 19, 14], ⟨689, true, (64267/500000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (64267/500000)⟩, ⟨469, true, (18363/100000)⟩, ⟨136, false, (71759/200000)⟩, ⟨167, true, (19643/200000)⟩, ⟨146, true, (369837/1000000)⟩, ⟨456, true, (14969/125000)⟩, ⟨368, true, (118141/1000000)⟩, ⟨69, false, (16557/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [60, 73, 93, 37, 94, 74, 70], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [61, 74, 94, 38, 92, 73, 29], ⟨678, true, (50283/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 73, 95, 97, 43, 7, 6], ⟨467, true, (158363/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [10, 69, 93, 32, 100, 8, 77], ⟨457, true, (27021/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [61, 8, 40, 89, 67, 63, 96], ⟨69, false, (12453/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [62, 9, 41, 90, 51, 87], ⟨346, true, (119137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 10, 42, 91, 94, 87, 22], ⟨368, true, (122841/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [62, 80, 49, 25, 109, 32, 108], ⟨27, true, (2509/20000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (2509/20000)⟩, ⟨368, true, (122841/1000000)⟩, ⟨346, true, (119137/1000000)⟩, ⟨69, false, (12453/20000)⟩, ⟨457, true, (27021/250000)⟩, ⟨467, true, (158363/1000000)⟩, ⟨678, true, (50283/500000)⟩, ⟨579, true, (28993/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [27, 5, 88, 2, 110, 33, 0], ⟨26, true, (132011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [28, 6, 89, 3, 18, 32, 102], ⟨16, true, (166207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [29, 7, 90, 4, 20, 96, 54], ⟨126, true, (192547/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [65, 82, 53, 45, 92, 86, 25], ⟨478, true, (133073/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,3, false⟩, [65, 40, 5, 50, 21, 36], ⟨36, true, (527/5000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [65, 80, 90, 55, 60, 26, 82], ⟨578, true, (6041/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [64, 82, 2, 87, 39, 115, 113], ⟨27, true, (36301/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [65, 83, 3, 88, 97, 31], ⟨137, true, (4123/31250)⟩⟩]
def state8 : List Endpoint := [⟨137, true, (4123/31250)⟩, ⟨27, true, (36301/250000)⟩, ⟨578, true, (6041/50000)⟩, ⟨36, true, (527/5000)⟩, ⟨478, true, (133073/1000000)⟩, ⟨126, true, (192547/1000000)⟩, ⟨16, true, (166207/1000000)⟩, ⟨26, true, (132011/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨137, true, (4123/31250)⟩, ⟨27, true, (36301/250000)⟩, ⟨578, true, (6041/50000)⟩, ⟨36, true, (527/5000)⟩, ⟨478, true, (133073/1000000)⟩, ⟨126, true, (192547/1000000)⟩, ⟨16, true, (166207/1000000)⟩, ⟨26, true, (132011/1000000)⟩, ⟨368, true, (122841/1000000)⟩, ⟨69, false, (12453/20000)⟩, ⟨457, true, (27021/250000)⟩, ⟨467, true, (158363/1000000)⟩, ⟨678, true, (50283/500000)⟩, ⟨579, true, (28993/250000)⟩, ⟨689, true, (64267/500000)⟩, ⟨469, true, (18363/100000)⟩, ⟨136, false, (71759/200000)⟩, ⟨167, true, (19643/200000)⟩, ⟨146, true, (369837/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨269, true, (124233/1000000)⟩, ⟨89, true, (173427/500000)⟩, ⟨69, true, (56811/200000)⟩, ⟨14, true, (298429/1000000)⟩, ⟨38, true, (279531/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨136, true, (27513/200000)⟩, ⟨149, true, (2259/20000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 28, 36, 37, 39, 40, 44, 48, 54, 59, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 117, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [31, 48, 2, 50, 75, 20, 25], ⟨37, true, (153969/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [31, 28, 48, 49, 7, 70, 24], ⟨67, true, (64423/500000)⟩⟩, ⟨.polynomial 48, [9, 71, 64], ⟨28, true, (318011/1000000)⟩⟩, ⟨.polynomial 49, [6, 72, 11], ⟨38, true, (321241/1000000)⟩⟩, ⟨.polynomial 49, [45, 73, 12], ⟨36, false, (80887/250000)⟩⟩, ⟨.polynomial 50, [4, 73, 61], ⟨39, true, (246969/500000)⟩⟩, ⟨.polynomial 51, [78, 74, 19], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 52, [5, 75, 53], ⟨69, true, (157423/500000)⟩⟩]
def state9 : List Endpoint := [⟨69, true, (157423/500000)⟩, ⟨59, true, (75493/250000)⟩, ⟨39, true, (246969/500000)⟩, ⟨36, false, (80887/250000)⟩, ⟨38, true, (321241/1000000)⟩, ⟨28, true, (318011/1000000)⟩, ⟨67, true, (64423/500000)⟩, ⟨37, true, (153969/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [46, 71, 13], ⟨146, false, (147737/250000)⟩⟩, ⟨.polynomial 54, [72, 30, 24], ⟨249, true, (400863/1000000)⟩⟩, ⟨.polynomial 55, [38, 18, 36], ⟨138, true, (101021/250000)⟩⟩, ⟨.polynomial 56, [11, 67, 58], ⟨139, true, (19871/62500)⟩⟩, ⟨.polynomial 57, [70, 20, 24], ⟨378, true, (316407/1000000)⟩⟩, ⟨.polynomial 58, [21, 70, 27], ⟨389, true, (551/1600)⟩⟩, ⟨.polynomial 59, [66, 18, 62], ⟨148, true, (319073/1000000)⟩⟩, ⟨.polynomial 60, [32, 62, 61], ⟨169, true, (56843/200000)⟩⟩]
def state10 : List Endpoint := [⟨169, true, (56843/200000)⟩, ⟨148, true, (319073/1000000)⟩, ⟨389, true, (551/1600)⟩, ⟨378, true, (316407/1000000)⟩, ⟨139, true, (19871/62500)⟩, ⟨138, true, (101021/250000)⟩, ⟨249, true, (400863/1000000)⟩, ⟨146, false, (147737/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [93, 44, 36, 83, 11], ⟨123, true, (14967/125000)⟩⟩, ⟨.polynomial 62, [94, 74, 11, 84, 12], ⟨239, true, (42177/250000)⟩⟩, ⟨.polynomial 63, [14, 75, 12, 26, 51], ⟨36, true, (131233/1000000)⟩⟩, ⟨.polynomial 7, [2, 78, 85, 79, 53], ⟨234, true, (109677/1000000)⟩⟩, ⟨.polynomial 8, [0, 38, 83, 80, 58], ⟨346, true, (59957/500000)⟩⟩, ⟨.polynomial 9, [1, 6, 85, 80, 57], ⟨248, true, (56781/500000)⟩⟩, ⟨.polynomial 64, [76, 51, 75, 7, 41], ⟨489, true, (131301/1000000)⟩⟩, ⟨.polynomial 65, [87, 40, 28, 75, 14], ⟨127, true, (36411/250000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (36411/250000)⟩, ⟨489, true, (131301/1000000)⟩, ⟨248, true, (56781/500000)⟩, ⟨346, true, (59957/500000)⟩, ⟨234, true, (109677/1000000)⟩, ⟨36, true, (131233/1000000)⟩, ⟨239, true, (42177/250000)⟩, ⟨123, true, (14967/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [84, 73, 12, 79, 59], ⟨149, true, (29609/250000)⟩⟩, ⟨.polynomial 66, [85, 42, 53, 77, 16], ⟨137, true, (136991/1000000)⟩⟩, ⟨.polynomial 67, [5, 10, 83, 44, 42], ⟨469, true, (3817/20000)⟩⟩, ⟨.polynomial 13, [87, 96, 12, 8, 86, 33, 61], ⟨46, true, (88313/500000)⟩⟩, ⟨.polynomial 16, [97, 18, 50, 91, 20, 6, 73], ⟨689, true, (152597/1000000)⟩⟩, ⟨.polynomial 17, [13, 9, 86, 93, 17, 92, 66], ⟨136, true, (28587/200000)⟩⟩, ⟨.polynomial 68, [15, 97, 19, 93, 89, 35, 66], ⟨268, true, (2429/25000)⟩⟩, ⟨.polynomial 69, [105, 5, 41, 51, 103, 91, 66], ⟨47, true, (8449/62500)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (8449/62500)⟩, ⟨268, true, (2429/25000)⟩, ⟨136, true, (28587/200000)⟩, ⟨689, true, (152597/1000000)⟩, ⟨46, true, (88313/500000)⟩, ⟨469, true, (3817/20000)⟩, ⟨137, true, (136991/1000000)⟩, ⟨149, true, (29609/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [84, 40, 80, 11, 17, 90, 48], ⟨478, true, (72813/500000)⟩⟩, ⟨.polynomial 71, [2, 27, 102, 15, 30, 90, 66], ⟨26, true, (135153/1000000)⟩⟩, ⟨.polynomial 21, [109, 86, 106, 94, 33, 89, 74], ⟨357, true, (40469/200000)⟩⟩, ⟨.polynomial 72, [102, 10, 92, 99, 17, 53, 71], ⟨269, true, (157389/1000000)⟩⟩, ⟨.polynomial 23, [23, 11, 22, 88, 92, 21, 72], ⟨789, true, (113149/1000000)⟩⟩, ⟨.polynomial 73, [22, 2, 26, 47, 96, 87, 73], ⟨578, true, (133357/1000000)⟩⟩, ⟨.polynomial 74, [18, 55, 102, 96, 21, 49, 74], ⟨267, true, (107559/1000000)⟩⟩, ⟨.polynomial 75, [99, 108, 63, 47, 59, 90, 81], ⟨168, true, (153871/1000000)⟩⟩]
def state13 : List Endpoint := [⟨168, true, (153871/1000000)⟩, ⟨267, true, (107559/1000000)⟩, ⟨578, true, (133357/1000000)⟩, ⟨789, true, (113149/1000000)⟩, ⟨269, true, (157389/1000000)⟩, ⟨357, true, (40469/200000)⟩, ⟨26, true, (135153/1000000)⟩, ⟨478, true, (72813/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨168, true, (153871/1000000)⟩, ⟨267, true, (107559/1000000)⟩, ⟨578, true, (133357/1000000)⟩, ⟨789, true, (113149/1000000)⟩, ⟨269, true, (157389/1000000)⟩, ⟨26, true, (135153/1000000)⟩, ⟨478, true, (72813/500000)⟩, ⟨47, true, (8449/62500)⟩, ⟨268, true, (2429/25000)⟩, ⟨136, true, (28587/200000)⟩, ⟨689, true, (152597/1000000)⟩, ⟨46, true, (88313/500000)⟩, ⟨469, true, (3817/20000)⟩, ⟨137, true, (136991/1000000)⟩, ⟨127, true, (36411/250000)⟩, ⟨489, true, (131301/1000000)⟩, ⟨346, true, (59957/500000)⟩, ⟨234, true, (109677/1000000)⟩, ⟨36, true, (131233/1000000)⟩, ⟨123, true, (14967/125000)⟩, ⟨169, true, (56843/200000)⟩, ⟨378, true, (316407/1000000)⟩, ⟨146, false, (147737/250000)⟩, ⟨69, true, (157423/500000)⟩, ⟨59, true, (75493/250000)⟩, ⟨39, true, (246969/500000)⟩, ⟨36, false, (80887/250000)⟩, ⟨67, true, (64423/500000)⟩, ⟨27, true, (36301/250000)⟩, ⟨126, true, (192547/1000000)⟩, ⟨368, true, (122841/1000000)⟩, ⟨69, false, (12453/20000)⟩, ⟨467, true, (158363/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 23, 24, 27, 31, 32, 33, 34, 35, 38, 41, 45, 48, 49, 51, 53, 59, 60, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [78, 52, 76, 21, 35, 2, 40], ⟨78, true, (199971/1000000)⟩⟩, ⟨.polynomial 29, [66, 52, 60, 61, 65, 34, 41], ⟨479, true, (59017/500000)⟩⟩, ⟨.polynomial 30, [7, 13, 68], ⟨24, true, (404779/1000000)⟩⟩, ⟨.polynomial 76, [8, 75, 11], ⟨28, true, (325313/1000000)⟩⟩, ⟨.polynomial 31, [22, 76, 34], ⟨38, true, (173537/500000)⟩⟩, ⟨.polynomial 32, [12, 79, 61], ⟨14, true, (10037/31250)⟩⟩, ⟨.polynomial 33, [13, 77, 4], ⟨49, true, (173109/500000)⟩⟩, ⟨.polynomial 35, [6, 78, 10], ⟨89, true, (10153/25000)⟩⟩]
def state14 : List Endpoint := [⟨89, true, (10153/25000)⟩, ⟨49, true, (173109/500000)⟩, ⟨14, true, (10037/31250)⟩, ⟨38, true, (173537/500000)⟩, ⟨28, true, (325313/1000000)⟩, ⟨24, true, (404779/1000000)⟩, ⟨479, true, (59017/500000)⟩, ⟨78, true, (199971/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [74, 9, 40], ⟨247, true, (179461/500000)⟩⟩, ⟨.polynomial 36, [50, 22, 65], ⟨347, false, (80813/125000)⟩⟩, ⟨.polynomial 37, [26, 72, 42], ⟨347, true, (371277/1000000)⟩⟩, ⟨.polynomial 38, [27, 72, 23], ⟨349, true, (100941/250000)⟩⟩, ⟨.polynomial 39, [21, 42, 12], ⟨138, true, (419647/1000000)⟩⟩, ⟨.polynomial 40, [43, 74, 23], ⟨389, true, (184219/500000)⟩⟩, ⟨.polynomial 41, [70, 20, 66], ⟨148, true, (165813/500000)⟩⟩, ⟨.polynomial 78, [50, 41], ⟨16, true, (190759/1000000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (190759/1000000)⟩, ⟨148, true, (165813/500000)⟩, ⟨389, true, (184219/500000)⟩, ⟨138, true, (419647/1000000)⟩, ⟨349, true, (100941/250000)⟩, ⟨347, true, (371277/1000000)⟩, ⟨347, false, (80813/125000)⟩, ⟨247, true, (179461/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 79, [36, 38], ⟨149, true, (60017/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 83, 28, 22, 12, 86, 80], ⟨368, true, (31811/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 26, 90, 23, 95, 86, 76], ⟨456, true, (120403/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 27, 91, 24, 13, 86, 4], ⟨146, true, (97789/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [68, 28, 92, 25, 94, 34, 72], ⟨167, true, (51247/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [67, 3, 93, 39, 28, 10, 27], ⟨467, true, (178431/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [68, 4, 94, 40, 15, 10, 37], ⟨469, true, (114489/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [69, 5, 95, 41, 15, 9], ⟨689, true, (15933/100000)⟩⟩]
def state16 : List Endpoint := [⟨689, true, (15933/100000)⟩, ⟨469, true, (114489/500000)⟩, ⟨467, true, (178431/1000000)⟩, ⟨167, true, (51247/500000)⟩, ⟨146, true, (97789/250000)⟩, ⟨456, true, (120403/1000000)⟩, ⟨368, true, (31811/250000)⟩, ⟨149, true, (60017/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [69, 80, 98, 31, 48, 81, 77], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [70, 81, 99, 32, 97, 80, 25], ⟨678, true, (12991/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [57, 76, 97, 53, 103, 7, 83], ⟨457, true, (109141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [70, 7, 56, 93, 74, 71, 100], ⟨69, false, (77071/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [71, 8, 57, 94, 71], ⟨126, false, (392339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [72, 9, 58, 95, 46, 93], ⟨346, true, (61291/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 10, 59, 96, 99, 93, 17], ⟨368, true, (63829/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [74, 87, 45, 22, 50, 72], ⟨137, false, (102967/250000)⟩⟩]
def state17 : List Endpoint := [⟨137, false, (102967/250000)⟩, ⟨368, true, (63829/500000)⟩, ⟨346, true, (61291/500000)⟩, ⟨126, false, (392339/1000000)⟩, ⟨69, false, (77071/125000)⟩, ⟨457, true, (109141/1000000)⟩, ⟨678, true, (12991/125000)⟩, ⟨579, true, (118809/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨137, false, (102967/250000)⟩, ⟨368, true, (63829/500000)⟩, ⟨346, true, (61291/500000)⟩, ⟨126, false, (392339/1000000)⟩, ⟨69, false, (77071/125000)⟩, ⟨457, true, (109141/1000000)⟩, ⟨678, true, (12991/125000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨689, true, (15933/100000)⟩, ⟨469, true, (114489/500000)⟩, ⟨467, true, (178431/1000000)⟩, ⟨167, true, (51247/500000)⟩, ⟨146, true, (97789/250000)⟩, ⟨149, true, (60017/500000)⟩, ⟨16, true, (190759/1000000)⟩, ⟨148, true, (165813/500000)⟩, ⟨347, true, (371277/1000000)⟩, ⟨347, false, (80813/125000)⟩, ⟨89, true, (10153/25000)⟩, ⟨14, true, (10037/31250)⟩, ⟨38, true, (173537/500000)⟩, ⟨28, true, (325313/1000000)⟩, ⟨24, true, (404779/1000000)⟩, ⟨78, true, (199971/1000000)⟩, ⟨168, true, (153871/1000000)⟩, ⟨789, true, (113149/1000000)⟩, ⟨269, true, (157389/1000000)⟩, ⟨268, true, (2429/25000)⟩, ⟨136, true, (28587/200000)⟩, ⟨46, true, (88313/500000)⟩, ⟨137, true, (136991/1000000)⟩, ⟨127, true, (36411/250000)⟩, ⟨123, true, (14967/125000)⟩, ⟨146, false, (147737/250000)⟩, ⟨69, true, (157423/500000)⟩, ⟨39, true, (246969/500000)⟩, ⟨27, true, (36301/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 21, 22, 24, 26, 27, 28, 29, 31, 32, 35, 36, 40, 41, 43, 45, 46, 51, 54, 55, 57, 60, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 111, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [44, 58, 30, 16, 65, 15], ⟨478, true, (75171/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [18, 11, 65, 3, 81, 23, 37], ⟨26, true, (147747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [19, 12, 66, 4, 34, 71, 33], ⟨126, true, (25907/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [44, 11, 66, 4, 23, 38], ⟨36, true, (138163/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [37, 15, 14, 62, 70, 32], ⟨137, true, (142861/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [45, 60, 4, 63, 27, 84, 26], ⟨27, true, (160199/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [45, 31, 60, 61, 44, 26, 41], ⟨37, true, (63429/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [46, 32, 61, 62, 21, 81, 41], ⟨67, true, (138931/1000000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (138931/1000000)⟩, ⟨37, true, (63429/200000)⟩, ⟨27, true, (160199/1000000)⟩, ⟨137, true, (142861/1000000)⟩, ⟨36, true, (138163/1000000)⟩, ⟨126, true, (25907/125000)⟩, ⟨26, true, (147747/1000000)⟩, ⟨478, true, (75171/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 48, [6, 82, 35], ⟨28, true, (337907/1000000)⟩⟩, ⟨.polynomial 80, [5, 38, 11], ⟨34, true, (437371/1000000)⟩⟩, ⟨.polynomial 49, [6, 84, 11], ⟨38, true, (358821/1000000)⟩⟩, ⟨.polynomial 49, [60, 85, 12], ⟨36, false, (318731/1000000)⟩⟩, ⟨.polynomial 50, [5, 85, 74], ⟨39, true, (100629/200000)⟩⟩, ⟨.polynomial 51, [90, 86, 20], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 52, [6, 87, 67], ⟨69, true, (324931/1000000)⟩⟩, ⟨.polynomial 53, [61, 83, 12], ⟨146, false, (576239/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, false, (576239/1000000)⟩, ⟨69, true, (324931/1000000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨39, true, (100629/200000)⟩, ⟨36, false, (318731/1000000)⟩, ⟨38, true, (358821/1000000)⟩, ⟨34, true, (437371/1000000)⟩, ⟨28, true, (337907/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [84, 42, 25], ⟨249, true, (479367/1000000)⟩⟩, ⟨.polynomial 81, [19, 81, 27], ⟨347, true, (394013/1000000)⟩⟩, ⟨.polynomial 55, [46, 19, 42], ⟨138, true, (26529/62500)⟩⟩, ⟨.polynomial 56, [14, 81, 73], ⟨139, true, (328861/1000000)⟩⟩, ⟨.polynomial 57, [84, 21, 26], ⟨378, true, (162293/500000)⟩⟩, ⟨.polynomial 58, [22, 84, 29], ⟨389, true, (94997/250000)⟩⟩, ⟨.polynomial 59, [80, 21, 77], ⟨148, true, (168171/500000)⟩⟩, ⟨.polynomial 60, [34, 77, 76], ⟨169, true, (144247/500000)⟩⟩]
def state20 : List Endpoint := [⟨169, true, (144247/500000)⟩, ⟨148, true, (168171/500000)⟩, ⟨389, true, (94997/250000)⟩, ⟨378, true, (162293/500000)⟩, ⟨139, true, (328861/1000000)⟩, ⟨138, true, (26529/62500)⟩, ⟨347, true, (394013/1000000)⟩, ⟨249, true, (479367/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [104, 52, 62, 96, 12], ⟨123, true, (123113/1000000)⟩⟩, ⟨.polynomial 82, [105, 89, 18, 97, 13], ⟨237, true, (14959/125000)⟩⟩, ⟨.polynomial 62, [106, 89, 13, 98, 14], ⟨239, true, (21743/125000)⟩⟩, ⟨.polynomial 63, [16, 90, 14, 28, 68], ⟨36, true, (2829/20000)⟩⟩, ⟨.polynomial 7, [3, 93, 99, 94, 70], ⟨234, true, (27533/250000)⟩⟩, ⟨.polynomial 9, [0, 6, 98, 94, 73], ⟨248, true, (57949/500000)⟩⟩, ⟨.polynomial 64, [90, 43, 89, 7, 67], ⟨489, true, (69351/500000)⟩⟩, ⟨.polynomial 83, [69, 8, 50, 12, 75], ⟨18, true, (262603/1000000)⟩⟩]
def state21 : List Endpoint := [⟨18, true, (262603/1000000)⟩, ⟨489, true, (69351/500000)⟩, ⟨248, true, (57949/500000)⟩, ⟨234, true, (27533/250000)⟩, ⟨36, true, (2829/20000)⟩, ⟨239, true, (21743/125000)⟩, ⟨237, true, (14959/125000)⟩, ⟨123, true, (123113/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [101, 43, 29, 90, 16], ⟨127, true, (156889/1000000)⟩⟩, ⟨.polynomial 66, [99, 44, 61, 91, 17], ⟨137, true, (36627/250000)⟩⟩, ⟨.polynomial 84, [106, 46, 102, 62, 37], ⟨346, true, (633/5000)⟩⟩, ⟨.polynomial 85, [17, 90, 14, 93, 35], ⟨478, true, (8113/50000)⟩⟩, ⟨.polynomial 13, [102, 110, 13, 8, 101, 50, 78], ⟨46, true, (941/5000)⟩⟩, ⟨.polynomial 86, [109, 60, 101, 28, 11, 111, 86], ⟨267, true, (113373/1000000)⟩⟩, ⟨.polynomial 15, [52, 8, 112, 107, 6, 106, 90], ⟨168, true, (80487/500000)⟩⟩, ⟨.polynomial 16, [113, 22, 57, 107, 24, 9, 91], ⟨689, true, (86963/500000)⟩⟩]
def state22 : List Endpoint := [⟨689, true, (86963/500000)⟩, ⟨168, true, (80487/500000)⟩, ⟨267, true, (113373/1000000)⟩, ⟨46, true, (941/5000)⟩, ⟨478, true, (8113/50000)⟩, ⟨346, true, (633/5000)⟩, ⟨137, true, (36627/250000)⟩, ⟨127, true, (156889/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨689, true, (86963/500000)⟩, ⟨168, true, (80487/500000)⟩, ⟨267, true, (113373/1000000)⟩, ⟨46, true, (941/5000)⟩, ⟨478, true, (8113/50000)⟩, ⟨346, true, (633/5000)⟩, ⟨137, true, (36627/250000)⟩, ⟨127, true, (156889/1000000)⟩, ⟨489, true, (69351/500000)⟩, ⟨234, true, (27533/250000)⟩, ⟨36, true, (2829/20000)⟩, ⟨239, true, (21743/125000)⟩, ⟨123, true, (123113/1000000)⟩, ⟨169, true, (144247/500000)⟩, ⟨148, true, (168171/500000)⟩, ⟨389, true, (94997/250000)⟩, ⟨378, true, (162293/500000)⟩, ⟨139, true, (328861/1000000)⟩, ⟨138, true, (26529/62500)⟩, ⟨146, false, (576239/1000000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨39, true, (100629/200000)⟩, ⟨36, false, (318731/1000000)⟩, ⟨34, true, (437371/1000000)⟩, ⟨27, true, (160199/1000000)⟩, ⟨126, true, (25907/125000)⟩, ⟨26, true, (147747/1000000)⟩, ⟨368, true, (63829/500000)⟩, ⟨69, false, (77071/125000)⟩, ⟨457, true, (109141/1000000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨469, true, (114489/500000)⟩, ⟨467, true, (178431/1000000)⟩, ⟨167, true, (51247/500000)⟩, ⟨146, true, (97789/250000)⟩, ⟨149, true, (60017/500000)⟩, ⟨14, true, (10037/31250)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 30, 34, 37, 38, 41, 44, 45, 47, 49, 50, 51, 52, 53, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [13, 9, 63, 69, 17, 68, 45], ⟨136, true, (144779/1000000)⟩⟩, ⟨.polynomial 68, [15, 73, 19, 69, 66, 26, 45], ⟨268, true, (20543/200000)⟩⟩, ⟨.polynomial 69, [80, 8, 31, 40, 79, 68, 45], ⟨47, true, (68703/500000)⟩⟩, ⟨.polynomial 72, [75, 38, 66, 72, 14, 37, 47], ⟨269, true, (163999/1000000)⟩⟩, ⟨.polynomial 23, [20, 39, 19, 62, 66, 18, 48], ⟨789, true, (120457/1000000)⟩⟩, ⟨.polynomial 87, [28, 38, 41, 69, 43, 37, 49], ⟨67, true, (7101/50000)⟩⟩, ⟨.polynomial 88, [29, 61, 42, 22, 44, 10, 50], ⟨78, true, (108499/500000)⟩⟩, ⟨.polynomial 29, [74, 61, 68, 69, 73, 37, 50], ⟨479, true, (3007/25000)⟩⟩]
def state23 : List Endpoint := [⟨479, true, (3007/25000)⟩, ⟨78, true, (108499/500000)⟩, ⟨67, true, (7101/50000)⟩, ⟨789, true, (120457/1000000)⟩, ⟨269, true, (163999/1000000)⟩, ⟨47, true, (68703/500000)⟩, ⟨268, true, (20543/200000)⟩, ⟨136, true, (144779/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 30, [34, 11, 76], ⟨24, true, (428947/1000000)⟩⟩, ⟨.polynomial 76, [35, 83, 7], ⟨28, true, (171731/500000)⟩⟩, ⟨.polynomial 31, [20, 84, 37], ⟨38, true, (90527/250000)⟩⟩, ⟨.polynomial 32, [8, 87, 69], ⟨14, true, (161703/500000)⟩⟩, ⟨.polynomial 33, [9, 85, 4], ⟨49, true, (175343/500000)⟩⟩, ⟨.polynomial 34, [7, 86, 66], ⟨69, true, (16401/50000)⟩⟩, ⟨.polynomial 35, [7, 87, 9], ⟨89, true, (86091/200000)⟩⟩, ⟨.polynomial 77, [83, 17, 47], ⟨247, true, (96201/250000)⟩⟩]
def state24 : List Endpoint := [⟨247, true, (96201/250000)⟩, ⟨89, true, (86091/200000)⟩, ⟨69, true, (16401/50000)⟩, ⟨49, true, (175343/500000)⟩, ⟨14, true, (161703/500000)⟩, ⟨38, true, (90527/250000)⟩, ⟨28, true, (171731/500000)⟩, ⟨24, true, (428947/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 89, [84, 12, 47], ⟨249, true, (485977/1000000)⟩⟩, ⟨.polynomial 36, [61, 23, 75], ⟨347, false, (636987/1000000)⟩⟩, ⟨.polynomial 37, [23, 82, 50], ⟨347, true, (398031/1000000)⟩⟩, ⟨.polynomial 41, [77, 23, 74], ⟨148, true, (17413/50000)⟩⟩, ⟨.polynomial 78, [58, 42], ⟨16, true, (192073/1000000)⟩⟩, ⟨.polynomial 79, [34, 40], ⟨149, true, (12599/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [74, 90, 25, 48, 11, 93, 87], ⟨368, true, (129271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [74, 21, 97, 49, 101, 93, 83], ⟨456, true, (15159/125000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (15159/125000)⟩, ⟨368, true, (129271/1000000)⟩, ⟨149, true, (12599/100000)⟩, ⟨16, true, (192073/1000000)⟩, ⟨148, true, (17413/50000)⟩, ⟨347, true, (398031/1000000)⟩, ⟨347, false, (636987/1000000)⟩, ⟨249, true, (485977/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 22, 98, 50, 12, 93, 4], ⟨146, true, (397361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 23, 99, 51, 22, 9, 29], ⟨467, true, (189143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [77, 24, 100, 52, 13, 9, 34], ⟨469, true, (121777/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [78, 25, 101, 53, 103, 34, 82], ⟨167, true, (52261/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [77, 5, 102, 38, 77], ⟨36, false, (158559/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,8, true⟩, [78, 6, 103, 39, 22, 45], ⟨678, true, (10797/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [78, 88, 106, 27, 50, 89, 86], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [59, 84, 104, 25, 109, 7, 90], ⟨457, true, (13679/125000)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (13679/125000)⟩, ⟨579, true, (2979/25000)⟩, ⟨678, true, (10797/100000)⟩, ⟨36, false, (158559/500000)⟩, ⟨167, true, (52261/500000)⟩, ⟨469, true, (121777/500000)⟩, ⟨467, true, (189143/1000000)⟩, ⟨146, true, (397361/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨457, true, (13679/125000)⟩, ⟨579, true, (2979/25000)⟩, ⟨678, true, (10797/100000)⟩, ⟨36, false, (158559/500000)⟩, ⟨167, true, (52261/500000)⟩, ⟨469, true, (121777/500000)⟩, ⟨467, true, (189143/1000000)⟩, ⟨146, true, (397361/1000000)⟩, ⟨368, true, (129271/1000000)⟩, ⟨149, true, (12599/100000)⟩, ⟨16, true, (192073/1000000)⟩, ⟨148, true, (17413/50000)⟩, ⟨347, true, (398031/1000000)⟩, ⟨347, false, (636987/1000000)⟩, ⟨89, true, (86091/200000)⟩, ⟨69, true, (16401/50000)⟩, ⟨14, true, (161703/500000)⟩, ⟨38, true, (90527/250000)⟩, ⟨28, true, (171731/500000)⟩, ⟨24, true, (428947/1000000)⟩, ⟨78, true, (108499/500000)⟩, ⟨789, true, (120457/1000000)⟩, ⟨269, true, (163999/1000000)⟩, ⟨268, true, (20543/200000)⟩, ⟨136, true, (144779/1000000)⟩, ⟨689, true, (86963/500000)⟩, ⟨168, true, (80487/500000)⟩, ⟨46, true, (941/5000)⟩, ⟨346, true, (633/5000)⟩, ⟨137, true, (36627/250000)⟩, ⟨127, true, (156889/1000000)⟩, ⟨123, true, (123113/1000000)⟩, ⟨146, false, (576239/1000000)⟩, ⟨39, true, (100629/200000)⟩, ⟨27, true, (160199/1000000)⟩, ⟨126, true, (25907/125000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 25, 27, 28, 30, 31, 32, 33, 35, 37, 38, 39, 44, 51, 53, 56, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [45, 7, 35, 67, 49, 46, 74], ⟨69, false, (307399/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [46, 8, 36, 68, 46], ⟨126, false, (193067/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [45, 9, 26, 30, 45], ⟨346, false, (66871/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [46, 60, 32, 15, 46], ⟨137, false, (48183/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [47, 61, 33, 16, 68, 15], ⟨478, true, (84009/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [18, 11, 68, 33, 84, 24, 39], ⟨26, true, (155403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [19, 12, 69, 34, 37, 74, 36], ⟨126, true, (8527/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [47, 32, 69, 15, 24, 40], ⟨36, true, (143069/1000000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (143069/1000000)⟩, ⟨126, true, (8527/40000)⟩, ⟨26, true, (155403/1000000)⟩, ⟨478, true, (84009/500000)⟩, ⟨137, false, (48183/125000)⟩, ⟨346, false, (66871/200000)⟩, ⟨126, false, (193067/500000)⟩, ⟨69, false, (307399/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [40, 12, 14, 65, 51, 5], ⟨347, false, (315007/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [41, 13, 15, 66, 74, 33], ⟨137, true, (2332/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [49, 64, 5, 67, 29, 88, 28], ⟨27, true, (82713/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [49, 32, 64, 65, 48, 28, 44], ⟨37, true, (80103/250000)⟩⟩, ⟨.polynomial 48, [6, 85, 35], ⟨28, true, (175559/500000)⟩⟩, ⟨.polynomial 80, [5, 40, 41], ⟨34, true, (457869/1000000)⟩⟩, ⟨.polynomial 49, [6, 87, 22], ⟨38, true, (18267/50000)⟩⟩, ⟨.polynomial 50, [3, 87, 76], ⟨39, true, (126603/250000)⟩⟩]
def state28 : List Endpoint := [⟨39, true, (126603/250000)⟩, ⟨38, true, (18267/50000)⟩, ⟨34, true, (457869/1000000)⟩, ⟨28, true, (175559/500000)⟩, ⟨37, true, (80103/250000)⟩, ⟨27, true, (82713/500000)⟩, ⟨137, true, (2332/15625)⟩, ⟨347, false, (315007/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [92, 88, 17], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 53, [84, 10, 24], ⟨124, true, (43971/62500)⟩⟩, ⟨.polynomial 53, [63, 85, 11], ⟨146, false, (7129/12500)⟩⟩, ⟨.polynomial 54, [86, 41, 24], ⟨249, true, (500553/1000000)⟩⟩, ⟨.polynomial 81, [48, 83, 26], ⟨347, true, (408743/1000000)⟩⟩, ⟨.polynomial 55, [45, 29, 47], ⟨138, true, (27189/62500)⟩⟩, ⟨.polynomial 56, [12, 83, 75], ⟨139, true, (20953/62500)⟩⟩, ⟨.polynomial 57, [86, 31, 25], ⟨378, true, (330241/1000000)⟩⟩]
def state29 : List Endpoint := [⟨378, true, (330241/1000000)⟩, ⟨139, true, (20953/62500)⟩, ⟨138, true, (27189/62500)⟩, ⟨347, true, (408743/1000000)⟩, ⟨249, true, (500553/1000000)⟩, ⟨146, false, (7129/12500)⟩, ⟨124, true, (43971/62500)⟩, ⟨59, true, (7629/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 58, [32, 86, 49], ⟨389, true, (396197/1000000)⟩⟩, ⟨.polynomial 59, [82, 20, 79], ⟨148, true, (177009/500000)⟩⟩, ⟨.polynomial 60, [30, 79, 78], ⟨169, true, (145261/500000)⟩⟩, ⟨.polynomial 61, [106, 51, 64, 98, 30], ⟨123, true, (3107/25000)⟩⟩, ⟨.polynomial 82, [107, 91, 16, 99, 31], ⟨237, true, (121239/1000000)⟩⟩, ⟨.polynomial 62, [108, 91, 13, 100, 32], ⟨239, true, (175787/1000000)⟩⟩, ⟨.polynomial 63, [15, 92, 14, 38, 70], ⟨36, true, (144117/1000000)⟩⟩, ⟨.polynomial 7, [3, 95, 101, 96, 72], ⟨234, true, (110289/1000000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (110289/1000000)⟩, ⟨36, true, (144117/1000000)⟩, ⟨239, true, (175787/1000000)⟩, ⟨237, true, (121239/1000000)⟩, ⟨123, true, (3107/25000)⟩, ⟨169, true, (145261/500000)⟩, ⟨148, true, (177009/500000)⟩, ⟨389, true, (396197/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 9, [0, 6, 14, 96, 75], ⟨248, true, (59597/500000)⟩⟩, ⟨.polynomial 64, [92, 42, 91, 7, 69], ⟨489, true, (36471/250000)⟩⟩, ⟨.polynomial 83, [71, 8, 50, 12, 77], ⟨18, true, (136601/500000)⟩⟩, ⟨.polynomial 65, [17, 39, 28, 92, 16], ⟨127, true, (81849/500000)⟩⟩, ⟨.polynomial 66, [101, 40, 60, 93, 17], ⟨137, true, (150797/1000000)⟩⟩, ⟨.polynomial 84, [108, 44, 104, 61, 35], ⟨346, true, (130573/1000000)⟩⟩, ⟨.polynomial 85, [17, 92, 14, 95, 34], ⟨478, true, (44573/250000)⟩⟩, ⟨.polynomial 90, [112, 15, 59, 47, 87], ⟨678, true, (21789/200000)⟩⟩]
def state31 : List Endpoint := [⟨678, true, (21789/200000)⟩, ⟨478, true, (44573/250000)⟩, ⟨346, true, (130573/1000000)⟩, ⟨137, true, (150797/1000000)⟩, ⟨127, true, (81849/500000)⟩, ⟨18, true, (136601/500000)⟩, ⟨489, true, (36471/250000)⟩, ⟨248, true, (59597/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨678, true, (21789/200000)⟩, ⟨478, true, (44573/250000)⟩, ⟨346, true, (130573/1000000)⟩, ⟨137, true, (150797/1000000)⟩, ⟨127, true, (81849/500000)⟩, ⟨18, true, (136601/500000)⟩, ⟨489, true, (36471/250000)⟩, ⟨248, true, (59597/500000)⟩, ⟨234, true, (110289/1000000)⟩, ⟨36, true, (144117/1000000)⟩, ⟨239, true, (175787/1000000)⟩, ⟨237, true, (121239/1000000)⟩, ⟨123, true, (3107/25000)⟩, ⟨169, true, (145261/500000)⟩, ⟨148, true, (177009/500000)⟩, ⟨389, true, (396197/1000000)⟩, ⟨378, true, (330241/1000000)⟩, ⟨139, true, (20953/62500)⟩, ⟨138, true, (27189/62500)⟩, ⟨249, true, (500553/1000000)⟩, ⟨146, false, (7129/12500)⟩, ⟨124, true, (43971/62500)⟩, ⟨59, true, (7629/25000)⟩, ⟨39, true, (126603/250000)⟩, ⟨34, true, (457869/1000000)⟩, ⟨28, true, (175559/500000)⟩, ⟨27, true, (82713/500000)⟩, ⟨347, false, (315007/500000)⟩, ⟨126, true, (8527/40000)⟩, ⟨26, true, (155403/1000000)⟩, ⟨69, false, (307399/500000)⟩, ⟨457, true, (13679/125000)⟩, ⟨579, true, (2979/25000)⟩, ⟨36, false, (158559/500000)⟩, ⟨167, true, (52261/500000)⟩, ⟨469, true, (121777/500000)⟩, ⟨467, true, (189143/1000000)⟩, ⟨146, true, (397361/1000000)⟩, ⟨368, true, (129271/1000000)⟩, ⟨149, true, (12599/100000)⟩, ⟨16, true, (192073/1000000)⟩, ⟨89, true, (86091/200000)⟩, ⟨69, true, (16401/50000)⟩, ⟨14, true, (161703/500000)⟩, ⟨78, true, (108499/500000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 29, 31, 33, 34, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 54, 55, 56, 60, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 13, [73, 80, 14, 9, 72, 40, 49], ⟨46, true, (193369/1000000)⟩⟩, ⟨.polynomial 86, [79, 45, 72, 26, 12, 81, 57], ⟨267, true, (14857/125000)⟩⟩, ⟨.polynomial 15, [42, 9, 82, 23, 7, 77, 61], ⟨168, true, (82413/500000)⟩⟩, ⟨.polynomial 16, [83, 22, 44, 78, 45, 10, 62], ⟨689, true, (182147/1000000)⟩⟩, ⟨.polynomial 17, [17, 12, 74, 25, 21, 79, 56], ⟨136, true, (18347/125000)⟩⟩, ⟨.polynomial 68, [19, 83, 23, 80, 77, 33, 56], ⟨268, true, (106339/1000000)⟩⟩, ⟨.polynomial 69, [90, 9, 37, 52, 89, 79, 56], ⟨47, true, (138349/1000000)⟩⟩, ⟨.polynomial 72, [85, 46, 77, 28, 17, 44, 58], ⟨269, true, (16771/100000)⟩⟩]
def state32 : List Endpoint := [⟨269, true, (16771/100000)⟩, ⟨47, true, (138349/1000000)⟩, ⟨268, true, (106339/1000000)⟩, ⟨136, true, (18347/125000)⟩, ⟨689, true, (182147/1000000)⟩, ⟨168, true, (82413/500000)⟩, ⟨267, true, (14857/125000)⟩, ⟨46, true, (193369/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 23, [24, 47, 23, 73, 77, 22, 59], ⟨789, true, (127071/1000000)⟩⟩, ⟨.polynomial 87, [33, 43, 52, 80, 55, 45, 60], ⟨67, true, (74561/500000)⟩⟩, ⟨.polynomial 88, [34, 72, 53, 26, 56, 11, 61], ⟨78, true, (113593/500000)⟩⟩, ⟨.polynomial 29, [85, 72, 79, 80, 84, 43, 61], ⟨479, true, (60279/500000)⟩⟩, ⟨.polynomial 30, [41, 11, 87], ⟨24, true, (110443/250000)⟩⟩, ⟨.polynomial 31, [22, 93, 51], ⟨38, true, (91597/250000)⟩⟩, ⟨.polynomial 32, [7, 96, 79], ⟨14, true, (324349/1000000)⟩⟩, ⟨.polynomial 33, [8, 94, 3], ⟨49, true, (351907/1000000)⟩⟩]
def state33 : List Endpoint := [⟨49, true, (351907/1000000)⟩, ⟨14, true, (324349/1000000)⟩, ⟨38, true, (91597/250000)⟩, ⟨24, true, (110443/250000)⟩, ⟨479, true, (60279/500000)⟩, ⟨78, true, (113593/500000)⟩, ⟨67, true, (74561/500000)⟩, ⟨789, true, (127071/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 34, [6, 95, 76], ⟨69, true, (167561/500000)⟩⟩, ⟨.polynomial 35, [6, 96, 8], ⟨89, true, (447257/1000000)⟩⟩, ⟨.polynomial 77, [93, 16, 54], ⟨247, true, (400999/1000000)⟩⟩, ⟨.polynomial 89, [94, 11, 54], ⟨249, true, (63033/125000)⟩⟩, ⟨.polynomial 37, [22, 91, 56], ⟨347, true, (103179/250000)⟩⟩, ⟨.polynomial 39, [16, 59, 18], ⟨138, true, (440873/1000000)⟩⟩, ⟨.polynomial 91, [93, 60, 22], ⟨378, true, (20701/62500)⟩⟩, ⟨.polynomial 41, [88, 24, 85], ⟨148, true, (91073/250000)⟩⟩]
def state34 : List Endpoint := [⟨148, true, (91073/250000)⟩, ⟨378, true, (20701/62500)⟩, ⟨138, true, (440873/1000000)⟩, ⟨347, true, (103179/250000)⟩, ⟨249, true, (63033/125000)⟩, ⟨247, true, (400999/1000000)⟩, ⟨89, true, (447257/1000000)⟩, ⟨69, true, (167561/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 78, [70, 57], ⟨16, true, (192513/1000000)⟩⟩, ⟨.polynomial 79, [38, 45], ⟨149, true, (32139/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [85, 101, 25, 55, 12, 103, 98], ⟨368, true, (129847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [85, 21, 107, 56, 113, 83], ⟨36, false, (314113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [86, 22, 108, 57, 112, 104, 95], ⟨456, true, (121839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 23, 109, 58, 14, 50, 5], ⟨146, true, (40477/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [88, 24, 110, 59, 23, 11, 31], ⟨467, true, (197753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [89, 25, 111, 60, 15, 11, 37], ⟨469, true, (253/1000)⟩⟩]
def state35 : List Endpoint := [⟨469, true, (253/1000)⟩, ⟨467, true, (197753/1000000)⟩, ⟨146, true, (40477/100000)⟩, ⟨456, true, (121839/1000000)⟩, ⟨36, false, (314113/1000000)⟩, ⟨368, true, (129847/1000000)⟩, ⟨149, true, (32139/250000)⟩, ⟨16, true, (192513/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨469, true, (253/1000)⟩, ⟨467, true, (197753/1000000)⟩, ⟨146, true, (40477/100000)⟩, ⟨456, true, (121839/1000000)⟩, ⟨36, false, (314113/1000000)⟩, ⟨368, true, (129847/1000000)⟩, ⟨149, true, (32139/250000)⟩, ⟨16, true, (192513/1000000)⟩, ⟨148, true, (91073/250000)⟩, ⟨378, true, (20701/62500)⟩, ⟨138, true, (440873/1000000)⟩, ⟨347, true, (103179/250000)⟩, ⟨247, true, (400999/1000000)⟩, ⟨89, true, (447257/1000000)⟩, ⟨69, true, (167561/500000)⟩, ⟨14, true, (324349/1000000)⟩, ⟨38, true, (91597/250000)⟩, ⟨24, true, (110443/250000)⟩, ⟨78, true, (113593/500000)⟩, ⟨67, true, (74561/500000)⟩, ⟨789, true, (127071/1000000)⟩, ⟨269, true, (16771/100000)⟩, ⟨47, true, (138349/1000000)⟩, ⟨268, true, (106339/1000000)⟩, ⟨136, true, (18347/125000)⟩, ⟨689, true, (182147/1000000)⟩, ⟨168, true, (82413/500000)⟩, ⟨46, true, (193369/1000000)⟩, ⟨346, true, (130573/1000000)⟩, ⟨137, true, (150797/1000000)⟩, ⟨127, true, (81849/500000)⟩, ⟨36, true, (144117/1000000)⟩, ⟨123, true, (3107/25000)⟩, ⟨146, false, (7129/12500)⟩, ⟨124, true, (43971/62500)⟩, ⟨59, true, (7629/25000)⟩, ⟨39, true, (126603/250000)⟩, ⟨27, true, (82713/500000)⟩, ⟨347, false, (315007/500000)⟩, ⟨126, true, (8527/40000)⟩, ⟨26, true, (155403/1000000)⟩, ⟨69, false, (307399/500000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 34, 35, 36, 41, 44, 52, 53, 54, 55, 58, 59, 60, 61, 62, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [54, 23, 76, 40, 78, 30, 58], ⟨167, true, (105749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,8, true⟩, [53, 6, 77, 32, 19, 10], ⟨678, true, (111797/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 63, 80, 24, 37, 64, 61], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [44, 59, 78, 22, 83, 6, 65], ⟨457, true, (21913/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [53, 6, 43, 75, 57, 54, 81], ⟨69, false, (153171/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [54, 7, 44, 76, 54], ⟨246, false, (5171/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [55, 8, 45, 77, 55], ⟨126, false, (15149/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 9, 46, 78, 80, 75, 17], ⟨368, true, (12991/100000)⟩⟩]
def state36 : List Endpoint := [⟨368, true, (12991/100000)⟩, ⟨126, false, (15149/40000)⟩, ⟨246, false, (5171/20000)⟩, ⟨69, false, (153171/250000)⟩, ⟨457, true, (21913/200000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨678, true, (111797/1000000)⟩, ⟨167, true, (105749/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [57, 69, 38, 20, 40, 56], ⟨137, false, (369309/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [57, 11, 33, 37, 57], ⟨346, false, (324949/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [58, 71, 39, 21, 78, 18], ⟨478, true, (90701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [49, 12, 78, 39, 93, 28, 48], ⟨26, true, (79747/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [50, 13, 79, 40, 44, 46, 42], ⟨126, true, (54489/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [58, 38, 79, 5, 29, 49], ⟨36, true, (144727/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [47, 13, 15, 75, 31, 95, 2], ⟨27, true, (2633/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [48, 14, 16, 76, 64, 9], ⟨247, false, (613209/1000000)⟩⟩]
def state37 : List Endpoint := [⟨247, false, (613209/1000000)⟩, ⟨27, true, (2633/15625)⟩, ⟨36, true, (144727/1000000)⟩, ⟨126, true, (54489/250000)⟩, ⟨26, true, (79747/500000)⟩, ⟨478, true, (90701/500000)⟩, ⟨346, false, (324949/1000000)⟩, ⟨137, false, (369309/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [49, 15, 17, 77, 64, 6], ⟨347, false, (156009/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [61, 37, 74, 75, 60, 33, 53], ⟨37, true, (321429/1000000)⟩⟩, ⟨.polynomial 48, [6, 94, 41], ⟨28, true, (358833/1000000)⟩⟩, ⟨.polynomial 80, [5, 46, 47], ⟨34, true, (468669/1000000)⟩⟩, ⟨.polynomial 49, [6, 96, 12], ⟨38, true, (367637/1000000)⟩⟩, ⟨.polynomial 50, [3, 96, 86], ⟨39, true, (507429/1000000)⟩⟩, ⟨.polynomial 53, [93, 9, 24], ⟨124, true, (357863/500000)⟩⟩, ⟨.polynomial 53, [72, 94, 10], ⟨146, false, (565539/1000000)⟩⟩]
def state38 : List Endpoint := [⟨146, false, (565539/1000000)⟩, ⟨124, true, (357863/500000)⟩, ⟨39, true, (507429/1000000)⟩, ⟨38, true, (367637/1000000)⟩, ⟨34, true, (468669/1000000)⟩, ⟨28, true, (358833/1000000)⟩, ⟨37, true, (321429/1000000)⟩, ⟨347, false, (156009/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨146, false, (565539/1000000)⟩, ⟨124, true, (357863/500000)⟩, ⟨39, true, (507429/1000000)⟩, ⟨38, true, (367637/1000000)⟩, ⟨34, true, (468669/1000000)⟩, ⟨28, true, (358833/1000000)⟩, ⟨37, true, (321429/1000000)⟩, ⟨347, false, (156009/250000)⟩, ⟨247, false, (613209/1000000)⟩, ⟨27, true, (2633/15625)⟩, ⟨126, true, (54489/250000)⟩, ⟨26, true, (79747/500000)⟩, ⟨478, true, (90701/500000)⟩, ⟨137, false, (369309/1000000)⟩, ⟨368, true, (12991/100000)⟩, ⟨126, false, (15149/40000)⟩, ⟨69, false, (153171/250000)⟩, ⟨457, true, (21913/200000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨678, true, (111797/1000000)⟩, ⟨167, true, (105749/1000000)⟩, ⟨469, true, (253/1000)⟩, ⟨467, true, (197753/1000000)⟩, ⟨146, true, (40477/100000)⟩, ⟨36, false, (314113/1000000)⟩, ⟨149, true, (32139/250000)⟩, ⟨16, true, (192513/1000000)⟩, ⟨89, true, (447257/1000000)⟩, ⟨69, true, (167561/500000)⟩, ⟨14, true, (324349/1000000)⟩, ⟨78, true, (113593/500000)⟩, ⟨269, true, (16771/100000)⟩, ⟨136, true, (18347/125000)⟩, ⟨689, true, (182147/1000000)⟩, ⟨168, true, (82413/500000)⟩, ⟨346, true, (130573/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 37, 38, 39, 42, 45, 48, 49, 50, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 54, [63, 31, 21], ⟨249, true, (51371/100000)⟩⟩, ⟨.polynomial 81, [36, 60, 23], ⟨347, true, (210663/500000)⟩⟩, ⟨.polynomial 55, [34, 16, 36], ⟨138, true, (55189/125000)⟩⟩, ⟨.polynomial 57, [62, 17, 22], ⟨378, true, (334707/1000000)⟩⟩, ⟨.polynomial 58, [18, 62, 37], ⟨389, true, (405057/1000000)⟩⟩, ⟨.polynomial 59, [58, 17, 56], ⟨148, true, (183701/500000)⟩⟩, ⟨.polynomial 60, [26, 56, 55], ⟨169, true, (291749/1000000)⟩⟩, ⟨.polynomial 61, [81, 39, 44, 73, 31], ⟨123, true, (6303/50000)⟩⟩]
def state39 : List Endpoint := [⟨123, true, (6303/50000)⟩, ⟨169, true, (291749/1000000)⟩, ⟨148, true, (183701/500000)⟩, ⟨389, true, (405057/1000000)⟩, ⟨378, true, (334707/1000000)⟩, ⟨138, true, (55189/125000)⟩, ⟨347, true, (210663/500000)⟩, ⟨249, true, (51371/100000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 82, [82, 67, 14, 74, 32], ⟨237, true, (1227/10000)⟩⟩, ⟨.polynomial 62, [83, 67, 11, 75, 33], ⟨239, true, (17777/100000)⟩⟩, ⟨.polynomial 63, [13, 68, 12, 24, 49], ⟨36, true, (145087/1000000)⟩⟩, ⟨.polynomial 7, [3, 71, 76, 72, 51], ⟨234, true, (110529/1000000)⟩⟩, ⟨.polynomial 9, [0, 6, 13, 72, 54], ⟨248, true, (3821/31250)⟩⟩, ⟨.polynomial 64, [68, 38, 67, 7, 49], ⟨489, true, (37683/250000)⟩⟩, ⟨.polynomial 83, [51, 8, 43, 11, 56], ⟨18, true, (280331/1000000)⟩⟩, ⟨.polynomial 65, [16, 35, 25, 68, 15], ⟨127, true, (169673/1000000)⟩⟩]
def state40 : List Endpoint := [⟨127, true, (169673/1000000)⟩, ⟨18, true, (280331/1000000)⟩, ⟨489, true, (37683/250000)⟩, ⟨248, true, (3821/31250)⟩, ⟨234, true, (110529/1000000)⟩, ⟨36, true, (145087/1000000)⟩, ⟨239, true, (17777/100000)⟩, ⟨237, true, (1227/10000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 66, [77, 36, 48, 69, 16], ⟨137, true, (76953/500000)⟩⟩, ⟨.polynomial 84, [83, 40, 80, 49, 32], ⟨346, true, (67719/500000)⟩⟩, ⟨.polynomial 85, [16, 69, 14, 71, 31], ⟨478, true, (38077/200000)⟩⟩, ⟨.polynomial 90, [87, 15, 49, 33, 64], ⟨678, true, (56213/500000)⟩⟩, ⟨.polynomial 13, [81, 88, 14, 9, 80, 46, 60], ⟨46, true, (9837/50000)⟩⟩, ⟨.polynomial 86, [87, 51, 80, 26, 12, 89, 66], ⟨267, true, (24439/200000)⟩⟩, ⟨.polynomial 15, [48, 9, 90, 23, 7, 85, 70], ⟨168, true, (33673/200000)⟩⟩, ⟨.polynomial 16, [91, 22, 50, 86, 51, 10, 71], ⟨689, true, (188907/1000000)⟩⟩]
def state41 : List Endpoint := [⟨689, true, (188907/1000000)⟩, ⟨168, true, (33673/200000)⟩, ⟨267, true, (24439/200000)⟩, ⟨46, true, (9837/50000)⟩, ⟨678, true, (56213/500000)⟩, ⟨478, true, (38077/200000)⟩, ⟨346, true, (67719/500000)⟩, ⟨137, true, (76953/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 92, [44, 12, 83, 25, 7, 87, 32], ⟨136, true, (3019/20000)⟩⟩, ⟨.polynomial 68, [19, 91, 22, 88, 85, 35, 67], ⟨268, true, (21791/200000)⟩⟩, ⟨.polynomial 69, [98, 9, 43, 63, 97, 87, 67], ⟨47, true, (139007/1000000)⟩⟩, ⟨.polynomial 72, [93, 52, 85, 28, 17, 50, 69], ⟨269, true, (171677/1000000)⟩⟩, ⟨.polynomial 23, [24, 53, 23, 81, 85, 22, 70], ⟨789, true, (131053/1000000)⟩⟩, ⟨.polynomial 87, [33, 49, 58, 88, 66, 51, 71], ⟨67, true, (153907/1000000)⟩⟩, ⟨.polynomial 88, [34, 81, 59, 26, 67, 11, 72], ⟨78, true, (234189/1000000)⟩⟩, ⟨.polynomial 29, [93, 81, 87, 88, 92, 49, 72], ⟨479, true, (7537/62500)⟩⟩]
def state42 : List Endpoint := [⟨479, true, (7537/62500)⟩, ⟨78, true, (234189/1000000)⟩, ⟨67, true, (153907/1000000)⟩, ⟨789, true, (131053/1000000)⟩, ⟨269, true, (171677/1000000)⟩, ⟨47, true, (139007/1000000)⟩, ⟨268, true, (21791/200000)⟩, ⟨136, true, (3019/20000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨479, true, (7537/62500)⟩, ⟨78, true, (234189/1000000)⟩, ⟨67, true, (153907/1000000)⟩, ⟨789, true, (131053/1000000)⟩, ⟨269, true, (171677/1000000)⟩, ⟨47, true, (139007/1000000)⟩, ⟨268, true, (21791/200000)⟩, ⟨136, true, (3019/20000)⟩, ⟨689, true, (188907/1000000)⟩, ⟨168, true, (33673/200000)⟩, ⟨267, true, (24439/200000)⟩, ⟨46, true, (9837/50000)⟩, ⟨678, true, (56213/500000)⟩, ⟨478, true, (38077/200000)⟩, ⟨346, true, (67719/500000)⟩, ⟨137, true, (76953/500000)⟩, ⟨127, true, (169673/1000000)⟩, ⟨489, true, (37683/250000)⟩, ⟨36, true, (145087/1000000)⟩, ⟨123, true, (6303/50000)⟩, ⟨169, true, (291749/1000000)⟩, ⟨146, false, (565539/1000000)⟩, ⟨124, true, (357863/500000)⟩, ⟨39, true, (507429/1000000)⟩, ⟨347, false, (156009/250000)⟩, ⟨27, true, (2633/15625)⟩, ⟨126, true, (54489/250000)⟩, ⟨26, true, (79747/500000)⟩, ⟨368, true, (12991/100000)⟩, ⟨69, false, (153171/250000)⟩, ⟨469, true, (253/1000)⟩, ⟨467, true, (197753/1000000)⟩, ⟨36, false, (314113/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 24, 25, 32, 33, 34, 39, 41, 42, 43, 46, 48, 53, 54, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 30, [27, 11, 56], ⟨24, true, (224617/500000)⟩⟩, ⟨.polynomial 31, [19, 62, 29], ⟨38, true, (367997/1000000)⟩⟩, ⟨.polynomial 32, [7, 65, 51], ⟨14, true, (325007/1000000)⟩⟩, ⟨.polynomial 33, [8, 63, 3], ⟨49, true, (352599/1000000)⟩⟩, ⟨.polynomial 34, [6, 64, 49], ⟨69, true, (339907/1000000)⟩⟩, ⟨.polynomial 35, [6, 65, 8], ⟨89, true, (229121/500000)⟩⟩, ⟨.polynomial 77, [62, 16, 37], ⟨247, true, (103237/250000)⟩⟩, ⟨.polynomial 89, [63, 11, 37], ⟨249, true, (517677/1000000)⟩⟩]
def state43 : List Endpoint := [⟨249, true, (517677/1000000)⟩, ⟨247, true, (103237/250000)⟩, ⟨89, true, (229121/500000)⟩, ⟨69, true, (339907/1000000)⟩, ⟨49, true, (352599/1000000)⟩, ⟨14, true, (325007/1000000)⟩, ⟨38, true, (367997/1000000)⟩, ⟨24, true, (224617/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [22, 62, 39], ⟨347, true, (426191/1000000)⟩⟩, ⟨.polynomial 39, [16, 37, 18], ⟨138, true, (17969/40000)⟩⟩, ⟨.polynomial 91, [64, 38, 22], ⟨378, true, (41917/125000)⟩⟩, ⟨.polynomial 41, [60, 24, 58], ⟨148, true, (75277/200000)⟩⟩, ⟨.polynomial 78, [45, 44], ⟨16, true, (48333/250000)⟩⟩, ⟨.polynomial 79, [33, 34], ⟨149, true, (130463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 70, 25, 41, 12, 72, 69], ⟨368, true, (8129/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [58, 21, 76, 42, 82, 56], ⟨36, false, (311377/1000000)⟩⟩]
def state44 : List Endpoint := [⟨36, false, (311377/1000000)⟩, ⟨368, true, (8129/62500)⟩, ⟨149, true, (130463/1000000)⟩, ⟨16, true, (48333/250000)⟩, ⟨148, true, (75277/200000)⟩, ⟨378, true, (41917/125000)⟩, ⟨138, true, (17969/40000)⟩, ⟨347, true, (426191/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [59, 22, 77, 43, 81, 73, 67], ⟨456, true, (15281/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 23, 78, 44, 14, 39, 5], ⟨146, true, (411361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [61, 24, 79, 45, 23, 11, 31], ⟨467, true, (204301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [62, 25, 80, 46, 15, 11, 36], ⟨469, true, (259559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [63, 26, 81, 47, 83, 36, 67], ⟨167, true, (106827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,8, true⟩, [62, 6, 82, 39, 22, 10], ⟨678, true, (7143/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [51, 67, 82, 24, 87, 5, 72], ⟨457, true, (27421/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [62, 5, 49, 79, 65, 63, 85], ⟨69, false, (152701/250000)⟩⟩]
def state45 : List Endpoint := [⟨69, false, (152701/250000)⟩, ⟨457, true, (27421/250000)⟩, ⟨678, true, (7143/62500)⟩, ⟨167, true, (106827/1000000)⟩, ⟨469, true, (259559/1000000)⟩, ⟨467, true, (204301/1000000)⟩, ⟨146, true, (411361/1000000)⟩, ⟨456, true, (15281/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [63, 6, 50, 80, 63], ⟨246, false, (123589/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [64, 7, 51, 81, 64], ⟨126, false, (186067/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 8, 52, 82, 84, 81, 16], ⟨368, true, (130797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [66, 76, 43, 20, 46, 65], ⟨137, false, (357171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [66, 10, 35, 42, 66], ⟨346, false, (39273/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [67, 78, 44, 20, 84, 17], ⟨478, true, (192883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [54, 11, 84, 44, 97, 29, 55], ⟨26, true, (81239/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [55, 12, 85, 45, 50, 53, 47], ⟨126, true, (223403/1000000)⟩⟩]
def state46 : List Endpoint := [⟨126, true, (223403/1000000)⟩, ⟨26, true, (81239/500000)⟩, ⟨478, true, (192883/1000000)⟩, ⟨346, false, (39273/125000)⟩, ⟨137, false, (357171/1000000)⟩, ⟨368, true, (130797/1000000)⟩, ⟨126, false, (186067/500000)⟩, ⟨246, false, (123589/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [67, 40, 85, 5, 30, 55], ⟨36, true, (36447/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [54, 12, 14, 82, 32, 99, 2], ⟨27, true, (34343/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [55, 13, 15, 83, 31, 21], ⟨17, true, (1456/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [56, 14, 16, 84, 74, 10], ⟨247, false, (303721/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [57, 15, 17, 85, 74, 7], ⟨347, false, (618461/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [71, 40, 83, 84, 70, 35, 60], ⟨37, true, (321783/1000000)⟩⟩, ⟨.polynomial 93, [7, 49, 94], ⟨24, true, (226109/500000)⟩⟩, ⟨.polynomial 48, [8, 100, 45], ⟨28, true, (364433/1000000)⟩⟩]
def state47 : List Endpoint := [⟨28, true, (364433/1000000)⟩, ⟨24, true, (226109/500000)⟩, ⟨37, true, (321783/1000000)⟩, ⟨347, false, (618461/1000000)⟩, ⟨247, false, (303721/500000)⟩, ⟨17, true, (1456/15625)⟩, ⟨27, true, (34343/200000)⟩, ⟨36, true, (36447/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨28, true, (364433/1000000)⟩, ⟨24, true, (226109/500000)⟩, ⟨37, true, (321783/1000000)⟩, ⟨347, false, (618461/1000000)⟩, ⟨247, false, (303721/500000)⟩, ⟨17, true, (1456/15625)⟩, ⟨27, true, (34343/200000)⟩, ⟨36, true, (36447/250000)⟩, ⟨126, true, (223403/1000000)⟩, ⟨26, true, (81239/500000)⟩, ⟨478, true, (192883/1000000)⟩, ⟨137, false, (357171/1000000)⟩, ⟨368, true, (130797/1000000)⟩, ⟨126, false, (186067/500000)⟩, ⟨69, false, (152701/250000)⟩, ⟨457, true, (27421/250000)⟩, ⟨678, true, (7143/62500)⟩, ⟨167, true, (106827/1000000)⟩, ⟨469, true, (259559/1000000)⟩, ⟨467, true, (204301/1000000)⟩, ⟨146, true, (411361/1000000)⟩, ⟨36, false, (311377/1000000)⟩, ⟨149, true, (130463/1000000)⟩, ⟨16, true, (48333/250000)⟩, ⟨89, true, (229121/500000)⟩, ⟨69, true, (339907/1000000)⟩, ⟨78, true, (234189/1000000)⟩, ⟨67, true, (153907/1000000)⟩, ⟨269, true, (171677/1000000)⟩, ⟨47, true, (139007/1000000)⟩, ⟨136, true, (3019/20000)⟩, ⟨689, true, (188907/1000000)⟩, ⟨168, true, (33673/200000)⟩, ⟨267, true, (24439/200000)⟩, ⟨46, true, (9837/50000)⟩, ⟨346, true, (67719/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 34, 35, 41, 42, 44, 45, 47, 48, 49, 50, 51, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 80, [7, 34, 35], ⟨34, true, (238983/500000)⟩⟩, ⟨.polynomial 49, [8, 65, 13], ⟨38, true, (73917/200000)⟩⟩, ⟨.polynomial 50, [4, 65, 57], ⟨39, true, (507783/1000000)⟩⟩, ⟨.polynomial 94, [32, 8, 55], ⟨14, true, (325191/1000000)⟩⟩, ⟨.polynomial 53, [63, 12, 24], ⟨124, true, (181941/250000)⟩⟩, ⟨.polynomial 53, [47, 64, 13], ⟨146, false, (140023/250000)⟩⟩, ⟨.polynomial 95, [65, 39, 25], ⟨247, true, (52437/125000)⟩⟩, ⟨.polynomial 54, [66, 35, 25], ⟨249, true, (131059/250000)⟩⟩]
def state48 : List Endpoint := [⟨249, true, (131059/250000)⟩, ⟨247, true, (52437/125000)⟩, ⟨146, false, (140023/250000)⟩, ⟨124, true, (181941/250000)⟩, ⟨14, true, (325191/1000000)⟩, ⟨39, true, (507783/1000000)⟩, ⟨38, true, (73917/200000)⟩, ⟨34, true, (238983/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 96, [43, 38, 28], ⟨134, true, (697749/1000000)⟩⟩, ⟨.polynomial 81, [44, 66, 28], ⟨347, true, (432739/1000000)⟩⟩, ⟨.polynomial 55, [40, 22, 42], ⟨138, true, (7033/15625)⟩⟩, ⟨.polynomial 57, [68, 23, 27], ⟨378, true, (67617/200000)⟩⟩, ⟨.polynomial 58, [24, 68, 43], ⟨389, true, (12897/31250)⟩⟩, ⟨.polynomial 59, [65, 23, 63], ⟨148, true, (378883/1000000)⟩⟩, ⟨.polynomial 60, [31, 63, 62], ⟨169, true, (292827/1000000)⟩⟩, ⟨.polynomial 61, [84, 45, 51, 77, 36], ⟨123, true, (64207/500000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (64207/500000)⟩, ⟨169, true, (292827/1000000)⟩, ⟨148, true, (378883/1000000)⟩, ⟨389, true, (12897/31250)⟩, ⟨378, true, (67617/200000)⟩, ⟨138, true, (7033/15625)⟩, ⟨347, true, (432739/1000000)⟩, ⟨134, true, (697749/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 82, [85, 73, 18, 78, 37], ⟨237, true, (30971/250000)⟩⟩, ⟨.polynomial 62, [86, 73, 14, 79, 38], ⟨239, true, (179437/1000000)⟩⟩, ⟨.polynomial 63, [16, 74, 15, 30, 56], ⟨36, true, (146069/1000000)⟩⟩, ⟨.polynomial 7, [3, 77, 80, 10, 58], ⟨234, true, (13919/125000)⟩⟩, ⟨.polynomial 9, [0, 6, 15, 78, 61], ⟨248, true, (125353/1000000)⟩⟩, ⟨.polynomial 83, [57, 7, 17, 10, 62], ⟨18, true, (287601/1000000)⟩⟩, ⟨.polynomial 97, [18, 39, 45, 74, 16], ⟨17, true, (753/8000)⟩⟩, ⟨.polynomial 65, [18, 40, 31, 75, 17], ⟨127, true, (87951/500000)⟩⟩]
def state50 : List Endpoint := [⟨127, true, (87951/500000)⟩, ⟨17, true, (753/8000)⟩, ⟨18, true, (287601/1000000)⟩, ⟨248, true, (125353/1000000)⟩, ⟨234, true, (13919/125000)⟩, ⟨36, true, (146069/1000000)⟩, ⟨239, true, (179437/1000000)⟩, ⟨237, true, (30971/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 66, [15, 41, 54, 76, 18], ⟨137, true, (79073/500000)⟩⟩, ⟨.polynomial 84, [87, 45, 84, 55, 38], ⟨346, true, (140527/1000000)⟩⟩, ⟨.polynomial 98, [85, 11, 54, 46, 39], ⟨469, true, (131477/500000)⟩⟩, ⟨.polynomial 85, [17, 77, 15, 79, 38], ⟨478, true, (100353/500000)⟩⟩, ⟨.polynomial 13, [19, 92, 14, 9, 86, 51, 67], ⟨46, true, (200309/1000000)⟩⟩, ⟨.polynomial 86, [91, 55, 86, 29, 12, 93, 73], ⟨267, true, (31143/250000)⟩⟩, ⟨.polynomial 99, [87, 31, 57, 10, 32, 89, 34], ⟨36, true, (146713/1000000)⟩⟩, ⟨.polynomial 15, [54, 10, 95, 26, 9, 90, 78], ⟨168, true, (21497/125000)⟩⟩]
def state51 : List Endpoint := [⟨168, true, (21497/125000)⟩, ⟨36, true, (146713/1000000)⟩, ⟨267, true, (31143/250000)⟩, ⟨46, true, (200309/1000000)⟩, ⟨478, true, (100353/500000)⟩, ⟨469, true, (131477/500000)⟩, ⟨346, true, (140527/1000000)⟩, ⟨137, true, (79073/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 100, [59, 11, 58, 91, 96, 25, 79], ⟨678, true, (23213/200000)⟩⟩, ⟨.polynomial 16, [97, 25, 57, 92, 58, 12, 80], ⟨689, true, (48543/250000)⟩⟩, ⟨.polynomial 92, [51, 14, 91, 29, 9, 93, 38], ⟨136, true, (9701/62500)⟩⟩, ⟨.polynomial 68, [21, 97, 24, 94, 93, 43, 76], ⟨268, true, (6979/62500)⟩⟩, ⟨.polynomial 69, [103, 11, 51, 72, 102, 27, 76], ⟨47, true, (140283/1000000)⟩⟩, ⟨.polynomial 72, [99, 59, 93, 32, 19, 57, 78], ⟨269, true, (43819/250000)⟩⟩, ⟨.polynomial 23, [26, 60, 25, 90, 93, 24, 79], ⟨789, true, (134313/1000000)⟩⟩, ⟨.polynomial 87, [38, 56, 35, 96, 75, 58, 80], ⟨67, true, (15779/100000)⟩⟩]
def state52 : List Endpoint := [⟨67, true, (15779/100000)⟩, ⟨789, true, (134313/1000000)⟩, ⟨269, true, (43819/250000)⟩, ⟨47, true, (140283/1000000)⟩, ⟨268, true, (6979/62500)⟩, ⟨136, true, (9701/62500)⟩, ⟨689, true, (48543/250000)⟩, ⟨678, true, (23213/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨67, true, (15779/100000)⟩, ⟨789, true, (134313/1000000)⟩, ⟨269, true, (43819/250000)⟩, ⟨47, true, (140283/1000000)⟩, ⟨268, true, (6979/62500)⟩, ⟨136, true, (9701/62500)⟩, ⟨689, true, (48543/250000)⟩, ⟨678, true, (23213/200000)⟩, ⟨168, true, (21497/125000)⟩, ⟨36, true, (146713/1000000)⟩, ⟨267, true, (31143/250000)⟩, ⟨46, true, (200309/1000000)⟩, ⟨478, true, (100353/500000)⟩, ⟨469, true, (131477/500000)⟩, ⟨346, true, (140527/1000000)⟩, ⟨137, true, (79073/500000)⟩, ⟨127, true, (87951/500000)⟩, ⟨17, true, (753/8000)⟩, ⟨123, true, (64207/500000)⟩, ⟨169, true, (292827/1000000)⟩, ⟨378, true, (67617/200000)⟩, ⟨146, false, (140023/250000)⟩, ⟨124, true, (181941/250000)⟩, ⟨14, true, (325191/1000000)⟩, ⟨39, true, (507783/1000000)⟩, ⟨34, true, (238983/500000)⟩, ⟨347, false, (618461/1000000)⟩, ⟨27, true, (34343/200000)⟩, ⟨126, true, (223403/1000000)⟩, ⟨26, true, (81239/500000)⟩, ⟨368, true, (130797/1000000)⟩, ⟨69, false, (152701/250000)⟩, ⟨467, true, (204301/1000000)⟩, ⟨36, false, (311377/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 28, 34, 35, 36, 37, 39, 43, 46, 48, 49, 52, 54, 59, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 88, [25, 48, 23, 20, 34, 12, 39], ⟨78, true, (48007/200000)⟩⟩, ⟨.polynomial 30, [30, 12, 58], ⟨24, true, (455787/1000000)⟩⟩, ⟨.polynomial 31, [11, 64, 32], ⟨38, true, (37051/100000)⟩⟩, ⟨.polynomial 32, [6, 20, 53], ⟨14, true, (20463/62500)⟩⟩, ⟨.polynomial 101, [68, 21, 53], ⟨15, true, (2241/8000)⟩⟩, ⟨.polynomial 34, [5, 66, 51], ⟨69, true, (34379/100000)⟩⟩, ⟨.polynomial 35, [5, 67, 7], ⟨89, true, (116837/250000)⟩⟩, ⟨.polynomial 77, [64, 17, 39], ⟨247, true, (421873/1000000)⟩⟩]
def state53 : List Endpoint := [⟨247, true, (421873/1000000)⟩, ⟨89, true, (116837/250000)⟩, ⟨69, true, (34379/100000)⟩, ⟨15, true, (2241/8000)⟩, ⟨14, true, (20463/62500)⟩, ⟨38, true, (37051/100000)⟩, ⟨24, true, (455787/1000000)⟩, ⟨78, true, (48007/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 89, [65, 10, 21], ⟨249, true, (53123/100000)⟩⟩, ⟨.polynomial 37, [23, 64, 41], ⟨347, true, (109457/250000)⟩⟩, ⟨.polynomial 39, [15, 40, 18], ⟨138, true, (457989/1000000)⟩⟩, ⟨.polynomial 91, [66, 41, 18], ⟨378, true, (169931/500000)⟩⟩, ⟨.polynomial 41, [62, 24, 60], ⟨148, true, (193353/500000)⟩⟩, ⟨.polynomial 78, [47, 46], ⟨16, true, (194079/1000000)⟩⟩, ⟨.polynomial 79, [33, 35], ⟨149, true, (16563/125000)⟩⟩, ⟨.polynomial 46, [10], ⟨13, true, (2241/8000)⟩⟩]
def state54 : List Endpoint := [⟨13, true, (2241/8000)⟩, ⟨149, true, (16563/125000)⟩, ⟨16, true, (194079/1000000)⟩, ⟨148, true, (193353/500000)⟩, ⟨378, true, (169931/500000)⟩, ⟨138, true, (457989/1000000)⟩, ⟨347, true, (109457/250000)⟩, ⟨249, true, (53123/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [60, 20, 78, 45, 83, 58], ⟨36, false, (4821/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [61, 21, 79, 46, 82, 75, 69], ⟨456, true, (7667/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 22, 80, 47, 14, 40, 5], ⟨146, true, (418293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 23, 81, 48, 22, 11, 31], ⟨467, true, (26263/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [64, 24, 82, 49, 37, 36, 68], ⟨167, true, (54097/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,8, true⟩, [63, 51, 83, 30, 20, 9], ⟨678, true, (29201/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [53, 68, 83, 22, 87, 4, 73], ⟨457, true, (549/5000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [63, 4, 51, 80, 66, 64, 86], ⟨69, false, (304413/500000)⟩⟩]
def state55 : List Endpoint := [⟨69, false, (304413/500000)⟩, ⟨457, true, (549/5000)⟩, ⟨678, true, (29201/250000)⟩, ⟨167, true, (54097/500000)⟩, ⟨467, true, (26263/125000)⟩, ⟨146, true, (418293/1000000)⟩, ⟨456, true, (7667/62500)⟩, ⟨36, false, (4821/15625)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [64, 5, 52, 81, 64], ⟨246, false, (234799/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [65, 6, 53, 82, 65], ⟨126, false, (182601/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 7, 54, 83, 85, 82, 15], ⟨368, true, (65863/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [67, 8, 55, 84, 18, 12], ⟨469, true, (13379/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [67, 9, 33, 42, 67], ⟨346, false, (151493/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [68, 79, 44, 19, 68], ⟨137, false, (345667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [69, 80, 45, 20, 86, 17], ⟨478, true, (40607/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [57, 11, 86, 45, 98, 29, 58], ⟨26, true, (165439/1000000)⟩⟩]
def state56 : List Endpoint := [⟨26, true, (165439/1000000)⟩, ⟨478, true, (40607/200000)⟩, ⟨137, false, (345667/1000000)⟩, ⟨346, false, (151493/500000)⟩, ⟨469, true, (13379/50000)⟩, ⟨368, true, (65863/500000)⟩, ⟨126, false, (182601/500000)⟩, ⟨246, false, (234799/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [58, 12, 87, 46, 50, 54, 48], ⟨126, true, (22933/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [69, 39, 87, 6, 30, 57], ⟨36, true, (146877/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [55, 13, 14, 84, 32, 100, 2], ⟨27, true, (43777/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [56, 14, 15, 85, 31, 21], ⟨17, true, (95471/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [57, 15, 16, 86, 76, 11], ⟨247, false, (600631/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [58, 16, 17, 87, 76, 8], ⟨347, false, (611953/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [73, 39, 85, 86, 22, 35, 62], ⟨37, true, (322991/1000000)⟩⟩, ⟨.polynomial 93, [7, 50, 96], ⟨24, true, (114687/250000)⟩⟩]
def state57 : List Endpoint := [⟨24, true, (114687/250000)⟩, ⟨37, true, (322991/1000000)⟩, ⟨347, false, (611953/1000000)⟩, ⟨247, false, (600631/1000000)⟩, ⟨17, true, (95471/1000000)⟩, ⟨27, true, (43777/250000)⟩, ⟨36, true, (146877/1000000)⟩, ⟨126, true, (22933/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨24, true, (114687/250000)⟩, ⟨37, true, (322991/1000000)⟩, ⟨347, false, (611953/1000000)⟩, ⟨247, false, (600631/1000000)⟩, ⟨17, true, (95471/1000000)⟩, ⟨27, true, (43777/250000)⟩, ⟨36, true, (146877/1000000)⟩, ⟨126, true, (22933/100000)⟩, ⟨26, true, (165439/1000000)⟩, ⟨478, true, (40607/200000)⟩, ⟨137, false, (345667/1000000)⟩, ⟨469, true, (13379/50000)⟩, ⟨368, true, (65863/500000)⟩, ⟨126, false, (182601/500000)⟩, ⟨69, false, (304413/500000)⟩, ⟨457, true, (549/5000)⟩, ⟨678, true, (29201/250000)⟩, ⟨167, true, (54097/500000)⟩, ⟨467, true, (26263/125000)⟩, ⟨146, true, (418293/1000000)⟩, ⟨36, false, (4821/15625)⟩, ⟨13, true, (2241/8000)⟩, ⟨149, true, (16563/125000)⟩, ⟨16, true, (194079/1000000)⟩, ⟨89, true, (116837/250000)⟩, ⟨69, true, (34379/100000)⟩, ⟨78, true, (48007/200000)⟩, ⟨67, true, (15779/100000)⟩, ⟨269, true, (43819/250000)⟩, ⟨47, true, (140283/1000000)⟩, ⟨268, true, (6979/62500)⟩, ⟨136, true, (9701/62500)⟩, ⟨689, true, (48543/250000)⟩, ⟨168, true, (21497/125000)⟩, ⟨267, true, (31143/250000)⟩, ⟨46, true, (200309/1000000)⟩, ⟨346, true, (140527/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 33, 34, 39, 40, 42, 43, 44, 45, 46, 48, 50, 51, 54, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 48, [8, 64, 30], ⟨28, true, (370103/1000000)⟩⟩, ⟨.polynomial 80, [7, 36, 37], ⟨34, true, (487713/1000000)⟩⟩, ⟨.polynomial 50, [3, 65, 57], ⟨39, true, (508991/1000000)⟩⟩, ⟨.polynomial 94, [32, 7, 55], ⟨14, true, (164377/500000)⟩⟩, ⟨.polynomial 53, [63, 11, 23], ⟨124, true, (740623/1000000)⟩⟩, ⟨.polynomial 53, [47, 64, 12], ⟨146, false, (110833/200000)⟩⟩, ⟨.polynomial 95, [65, 40, 24], ⟨247, true, (106919/250000)⟩⟩, ⟨.polynomial 54, [66, 35, 18], ⟨249, true, (33491/62500)⟩⟩]
def state58 : List Endpoint := [⟨249, true, (33491/62500)⟩, ⟨247, true, (106919/250000)⟩, ⟨146, false, (110833/200000)⟩, ⟨124, true, (740623/1000000)⟩, ⟨14, true, (164377/500000)⟩, ⟨39, true, (508991/1000000)⟩, ⟨34, true, (487713/1000000)⟩, ⟨28, true, (370103/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 96, [44, 39, 27], ⟨134, true, (178509/250000)⟩⟩, ⟨.polynomial 81, [45, 66, 27], ⟨347, true, (443631/1000000)⟩⟩, ⟨.polynomial 55, [41, 22, 43], ⟨138, true, (229459/500000)⟩⟩, ⟨.polynomial 57, [68, 23, 27], ⟨378, true, (34153/100000)⟩⟩, ⟨.polynomial 58, [24, 68, 44], ⟨389, true, (209449/500000)⟩⟩, ⟨.polynomial 59, [65, 22, 63], ⟨148, true, (77807/200000)⟩⟩, ⟨.polynomial 60, [31, 63, 62], ⟨169, true, (147097/500000)⟩⟩, ⟨.polynomial 61, [84, 46, 36, 77, 35], ⟨123, true, (65609/500000)⟩⟩]
def state59 : List Endpoint := [⟨123, true, (65609/500000)⟩, ⟨169, true, (147097/500000)⟩, ⟨148, true, (77807/200000)⟩, ⟨389, true, (209449/500000)⟩, ⟨378, true, (34153/100000)⟩, ⟨138, true, (229459/500000)⟩, ⟨347, true, (443631/1000000)⟩, ⟨134, true, (178509/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 82, [85, 73, 17, 78, 36], ⟨237, true, (62693/500000)⟩⟩, ⟨.polynomial 62, [86, 73, 14, 79, 37], ⟨239, true, (181449/1000000)⟩⟩, ⟨.polynomial 102, [16, 75, 19, 54, 20], ⟨36, true, (148289/1000000)⟩⟩, ⟨.polynomial 7, [3, 77, 80, 10, 58], ⟨234, true, (4557/40000)⟩⟩, ⟨.polynomial 9, [0, 6, 15, 78, 61], ⟨248, true, (129149/1000000)⟩⟩, ⟨.polynomial 83, [42, 7, 17, 10, 62], ⟨18, true, (18529/62500)⟩⟩, ⟨.polynomial 97, [18, 39, 45, 74, 16], ⟨17, true, (19351/200000)⟩⟩, ⟨.polynomial 65, [18, 40, 30, 75, 17], ⟨127, true, (183083/1000000)⟩⟩]
def state60 : List Endpoint := [⟨127, true, (183083/1000000)⟩, ⟨17, true, (19351/200000)⟩, ⟨18, true, (18529/62500)⟩, ⟨248, true, (129149/1000000)⟩, ⟨234, true, (4557/40000)⟩, ⟨36, true, (148289/1000000)⟩, ⟨239, true, (181449/1000000)⟩, ⟨237, true, (62693/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [15, 41, 55, 76, 18], ⟨137, true, (33091/200000)⟩⟩, ⟨.polynomial 84, [87, 44, 84, 56, 38], ⟨346, true, (73023/500000)⟩⟩, ⟨.polynomial 85, [16, 76, 14, 78, 36], ⟨478, true, (211243/1000000)⟩⟩, ⟨.polynomial 13, [18, 91, 13, 8, 85, 50, 66], ⟨46, true, (103003/500000)⟩⟩, ⟨.polynomial 86, [90, 54, 85, 27, 11, 92, 72], ⟨267, true, (126817/1000000)⟩⟩, ⟨.polynomial 99, [86, 29, 56, 9, 30, 88, 32], ⟨36, true, (150971/1000000)⟩⟩, ⟨.polynomial 15, [53, 9, 94, 25, 8, 89, 77], ⟨168, true, (176107/1000000)⟩⟩, ⟨.polynomial 100, [58, 10, 57, 90, 95, 24, 78], ⟨678, true, (119529/1000000)⟩⟩]
def state61 : List Endpoint := [⟨678, true, (119529/1000000)⟩, ⟨168, true, (176107/1000000)⟩, ⟨36, true, (150971/1000000)⟩, ⟨267, true, (126817/1000000)⟩, ⟨46, true, (103003/500000)⟩, ⟨478, true, (211243/1000000)⟩, ⟨346, true, (73023/500000)⟩, ⟨137, true, (33091/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 16, [96, 24, 56, 91, 57, 11, 79], ⟨689, true, (99781/500000)⟩⟩, ⟨.polynomial 92, [50, 13, 90, 28, 8, 92, 36], ⟨136, true, (10051/62500)⟩⟩, ⟨.polynomial 68, [20, 96, 23, 93, 92, 41, 75], ⟨268, true, (1786/15625)⟩⟩, ⟨.polynomial 69, [102, 10, 50, 56, 101, 26, 75], ⟨47, true, (143637/1000000)⟩⟩, ⟨.polynomial 72, [98, 58, 92, 31, 18, 55, 77], ⟨269, true, (44809/250000)⟩⟩, ⟨.polynomial 23, [25, 59, 24, 89, 92, 23, 78], ⟨789, true, (34339/250000)⟩⟩, ⟨.polynomial 87, [36, 55, 34, 95, 59, 56, 79], ⟨67, true, (162233/1000000)⟩⟩, ⟨.polynomial 88, [37, 89, 35, 27, 60, 12, 80], ⟨78, true, (247361/1000000)⟩⟩]
def state62 : List Endpoint := [⟨78, true, (247361/1000000)⟩, ⟨67, true, (162233/1000000)⟩, ⟨789, true, (34339/250000)⟩, ⟨269, true, (44809/250000)⟩, ⟨47, true, (143637/1000000)⟩, ⟨268, true, (1786/15625)⟩, ⟨136, true, (10051/62500)⟩, ⟨689, true, (99781/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨78, true, (247361/1000000)⟩, ⟨67, true, (162233/1000000)⟩, ⟨789, true, (34339/250000)⟩, ⟨269, true, (44809/250000)⟩, ⟨47, true, (143637/1000000)⟩, ⟨268, true, (1786/15625)⟩, ⟨136, true, (10051/62500)⟩, ⟨689, true, (99781/500000)⟩, ⟨678, true, (119529/1000000)⟩, ⟨168, true, (176107/1000000)⟩, ⟨36, true, (150971/1000000)⟩, ⟨267, true, (126817/1000000)⟩, ⟨46, true, (103003/500000)⟩, ⟨478, true, (211243/1000000)⟩, ⟨346, true, (73023/500000)⟩, ⟨137, true, (33091/200000)⟩, ⟨127, true, (183083/1000000)⟩, ⟨17, true, (19351/200000)⟩, ⟨123, true, (65609/500000)⟩, ⟨169, true, (147097/500000)⟩, ⟨146, false, (110833/200000)⟩, ⟨124, true, (740623/1000000)⟩, ⟨39, true, (508991/1000000)⟩, ⟨37, true, (322991/1000000)⟩, ⟨347, false, (611953/1000000)⟩, ⟨27, true, (43777/250000)⟩, ⟨126, true, (22933/100000)⟩, ⟨26, true, (165439/1000000)⟩, ⟨368, true, (65863/500000)⟩, ⟨69, false, (304413/500000)⟩, ⟨467, true, (26263/125000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 34, 35, 37, 41, 42, 45, 47, 48, 52, 54, 58, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 30, [27, 12, 53], ⟨24, true, (92889/200000)⟩⟩, ⟨.polynomial 103, [11, 13, 15], ⟨34, true, (503023/1000000)⟩⟩, ⟨.polynomial 31, [12, 60, 30], ⟨38, true, (375697/1000000)⟩⟩, ⟨.polynomial 32, [7, 20, 49], ⟨14, true, (20837/62500)⟩⟩, ⟨.polynomial 101, [64, 21, 49], ⟨15, true, (56551/200000)⟩⟩, ⟨.polynomial 77, [58, 16, 35], ⟨247, true, (429921/1000000)⟩⟩, ⟨.polynomial 104, [17, 11, 14], ⟨278, true, (7213/20000)⟩⟩, ⟨.polynomial 37, [21, 58, 37], ⟨347, true, (8983/20000)⟩⟩]
def state63 : List Endpoint := [⟨347, true, (8983/20000)⟩, ⟨278, true, (7213/20000)⟩, ⟨247, true, (429921/1000000)⟩, ⟨15, true, (56551/200000)⟩, ⟨14, true, (20837/62500)⟩, ⟨38, true, (375697/1000000)⟩, ⟨34, true, (503023/1000000)⟩, ⟨24, true, (92889/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 39, [14, 36, 17], ⟨138, true, (468649/1000000)⟩⟩, ⟨.polynomial 41, [55, 22, 53], ⟨148, true, (397243/1000000)⟩⟩, ⟨.polynomial 79, [29, 30], ⟨149, true, (134827/1000000)⟩⟩, ⟨.polynomial 46, [6], ⟨13, true, (56551/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [52, 17, 70, 39, 75, 50], ⟨36, false, (152891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [53, 18, 71, 40, 74, 67, 61], ⟨456, true, (24617/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [54, 19, 72, 41, 10, 35, 4], ⟨146, true, (213659/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [55, 20, 73, 42, 19, 9, 28], ⟨467, true, (43391/200000)⟩⟩]
def state64 : List Endpoint := [⟨467, true, (43391/200000)⟩, ⟨146, true, (213659/500000)⟩, ⟨456, true, (24617/200000)⟩, ⟨36, false, (152891/500000)⟩, ⟨13, true, (56551/200000)⟩, ⟨149, true, (134827/1000000)⟩, ⟨148, true, (397243/1000000)⟩, ⟨138, true, (468649/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [56, 21, 74, 43, 33, 32, 60], ⟨167, true, (55039/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [57, 22, 75, 44, 17, 10], ⟨678, true, (11987/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [47, 60, 75, 19, 79, 4, 65], ⟨457, true, (54959/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [55, 4, 45, 72, 58, 56, 78], ⟨69, false, (151563/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [56, 5, 46, 73, 56], ⟨246, false, (219847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [57, 6, 47, 74, 57], ⟨126, false, (356177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 7, 48, 75, 77, 74, 13], ⟨368, true, (66429/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, true⟩, [58, 8, 29, 37, 11, 19], ⟨16, true, (199021/1000000)⟩⟩]
def state65 : List Endpoint := [⟨16, true, (199021/1000000)⟩, ⟨368, true, (66429/500000)⟩, ⟨126, false, (356177/1000000)⟩, ⟨246, false, (219847/1000000)⟩, ⟨69, false, (151563/250000)⟩, ⟨457, true, (54959/500000)⟩, ⟨678, true, (11987/100000)⟩, ⟨167, true, (55039/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [59, 9, 30, 38, 59], ⟨346, false, (288361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [60, 71, 40, 17, 60], ⟨137, false, (66869/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [61, 72, 41, 18, 78, 16], ⟨478, true, (21343/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [51, 11, 78, 41, 90, 26, 52], ⟨26, true, (42261/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [52, 12, 79, 42, 26, 51], ⟨36, true, (153529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [53, 13, 80, 43, 47, 50, 45], ⟨126, true, (14763/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [50, 13, 14, 76, 29, 92, 2], ⟨27, true, (22443/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [51, 14, 15, 77, 27, 7], ⟨17, true, (99623/1000000)⟩⟩]
def state66 : List Endpoint := [⟨17, true, (99623/1000000)⟩, ⟨27, true, (22443/125000)⟩, ⟨126, true, (14763/62500)⟩, ⟨36, true, (153529/1000000)⟩, ⟨26, true, (42261/250000)⟩, ⟨478, true, (21343/100000)⟩, ⟨137, false, (66869/200000)⟩, ⟨346, false, (288361/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [52, 15, 16, 78, 68, 11], ⟨247, false, (592191/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [53, 16, 17, 79, 68, 8], ⟨347, false, (603689/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [65, 36, 77, 78, 22, 31, 56], ⟨37, true, (162887/500000)⟩⟩, ⟨.polynomial 93, [7, 47, 88], ⟨24, true, (9361/20000)⟩⟩, ⟨.polynomial 48, [8, 94, 41], ⟨28, true, (94087/250000)⟩⟩, ⟨.polynomial 80, [8, 49, 51], ⟨34, true, (505581/1000000)⟩⟩, ⟨.polynomial 50, [3, 95, 87], ⟨39, true, (255887/500000)⟩⟩, ⟨.polynomial 94, [43, 7, 85], ⟨14, true, (16813/50000)⟩⟩]
def state67 : List Endpoint := [⟨14, true, (16813/50000)⟩, ⟨39, true, (255887/500000)⟩, ⟨34, true, (505581/1000000)⟩, ⟨28, true, (94087/250000)⟩, ⟨24, true, (9361/20000)⟩, ⟨37, true, (162887/500000)⟩, ⟨347, false, (603689/1000000)⟩, ⟨247, false, (592191/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨14, true, (16813/50000)⟩, ⟨39, true, (255887/500000)⟩, ⟨34, true, (505581/1000000)⟩, ⟨28, true, (94087/250000)⟩, ⟨24, true, (9361/20000)⟩, ⟨37, true, (162887/500000)⟩, ⟨347, false, (603689/1000000)⟩, ⟨247, false, (592191/1000000)⟩, ⟨27, true, (22443/125000)⟩, ⟨126, true, (14763/62500)⟩, ⟨26, true, (42261/250000)⟩, ⟨478, true, (21343/100000)⟩, ⟨137, false, (66869/200000)⟩, ⟨368, true, (66429/500000)⟩, ⟨126, false, (356177/1000000)⟩, ⟨69, false, (151563/250000)⟩, ⟨457, true, (54959/500000)⟩, ⟨678, true, (11987/100000)⟩, ⟨167, true, (55039/500000)⟩, ⟨467, true, (43391/200000)⟩, ⟨146, true, (213659/500000)⟩, ⟨36, false, (152891/500000)⟩, ⟨13, true, (56551/200000)⟩, ⟨149, true, (134827/1000000)⟩, ⟨78, true, (247361/1000000)⟩, ⟨67, true, (162233/1000000)⟩, ⟨269, true, (44809/250000)⟩, ⟨136, true, (10051/62500)⟩, ⟨689, true, (99781/500000)⟩, ⟨168, true, (176107/1000000)⟩, ⟨267, true, (126817/1000000)⟩, ⟨346, true, (73023/500000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 40, 41, 43, 46, 47, 49, 51, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 53, [54, 9, 20], ⟨124, true, (378263/500000)⟩⟩, ⟨.polynomial 53, [38, 55, 10], ⟨146, false, (547287/1000000)⟩⟩, ⟨.polynomial 95, [56, 32, 21], ⟨247, true, (109193/250000)⟩⟩, ⟨.polynomial 96, [34, 30, 23], ⟨134, true, (36709/50000)⟩⟩, ⟨.polynomial 81, [35, 56, 23], ⟨347, true, (456001/1000000)⟩⟩, ⟨.polynomial 55, [32, 18, 34], ⟨138, true, (469781/1000000)⟩⟩, ⟨.polynomial 57, [58, 19, 23], ⟨378, true, (5402/15625)⟩⟩, ⟨.polynomial 58, [20, 58, 35], ⟨389, true, (21271/50000)⟩⟩]
def state68 : List Endpoint := [⟨389, true, (21271/50000)⟩, ⟨378, true, (5402/15625)⟩, ⟨138, true, (469781/1000000)⟩, ⟨347, true, (456001/1000000)⟩, ⟨134, true, (36709/50000)⟩, ⟨247, true, (109193/250000)⟩, ⟨146, false, (547287/1000000)⟩, ⟨124, true, (378263/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 59, [55, 19, 53], ⟨148, true, (39943/100000)⟩⟩, ⟨.polynomial 60, [27, 53, 52], ⟨169, true, (148039/500000)⟩⟩, ⟨.polynomial 61, [74, 37, 32, 67, 31], ⟨123, true, (67453/500000)⟩⟩, ⟨.polynomial 82, [75, 63, 16, 68, 32], ⟨237, true, (25473/200000)⟩⟩, ⟨.polynomial 62, [76, 63, 13, 69, 33], ⟨239, true, (91967/500000)⟩⟩, ⟨.polynomial 102, [15, 65, 18, 44, 19], ⟨36, true, (78349/500000)⟩⟩, ⟨.polynomial 7, [3, 67, 70, 10, 48], ⟨234, true, (117137/1000000)⟩⟩, ⟨.polynomial 9, [0, 6, 14, 68, 51], ⟨248, true, (133651/1000000)⟩⟩]
def state69 : List Endpoint := [⟨248, true, (133651/1000000)⟩, ⟨234, true, (117137/1000000)⟩, ⟨36, true, (78349/500000)⟩, ⟨239, true, (91967/500000)⟩, ⟨237, true, (25473/200000)⟩, ⟨123, true, (67453/500000)⟩, ⟨169, true, (148039/500000)⟩, ⟨148, true, (39943/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 105, [38, 36, 16, 43, 52], ⟨16, true, (199547/1000000)⟩⟩, ⟨.polynomial 83, [39, 8, 17, 11, 53], ⟨18, true, (154541/500000)⟩⟩, ⟨.polynomial 97, [18, 36, 1, 65, 16], ⟨17, true, (50771/500000)⟩⟩, ⟨.polynomial 65, [18, 37, 28, 66, 17], ⟨127, true, (192301/1000000)⟩⟩, ⟨.polynomial 66, [16, 38, 47, 67, 18], ⟨137, true, (34999/200000)⟩⟩, ⟨.polynomial 84, [78, 41, 75, 48, 35], ⟨346, true, (30713/200000)⟩⟩, ⟨.polynomial 98, [76, 12, 48, 42, 36], ⟨469, true, (292343/1000000)⟩⟩, ⟨.polynomial 85, [18, 68, 16, 70, 35], ⟨478, true, (44601/200000)⟩⟩]
def state70 : List Endpoint := [⟨478, true, (44601/200000)⟩, ⟨469, true, (292343/1000000)⟩, ⟨346, true, (30713/200000)⟩, ⟨137, true, (34999/200000)⟩, ⟨127, true, (192301/1000000)⟩, ⟨17, true, (50771/500000)⟩, ⟨18, true, (154541/500000)⟩, ⟨16, true, (199547/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 13, [20, 83, 15, 10, 77, 7, 58], ⟨46, true, (2707/12500)⟩⟩, ⟨.polynomial 86, [82, 49, 77, 28, 13, 84, 64], ⟨267, true, (64749/500000)⟩⟩, ⟨.polynomial 99, [78, 30, 51, 11, 31, 80, 33], ⟨36, true, (31351/200000)⟩⟩, ⟨.polynomial 15, [10, 11, 86, 26, 9, 81, 69], ⟨168, true, (182277/1000000)⟩⟩, ⟨.polynomial 100, [53, 12, 52, 82, 87, 25, 70], ⟨678, true, (123633/1000000)⟩⟩, ⟨.polynomial 92, [47, 14, 81, 28, 8, 83, 36], ⟨136, true, (168063/1000000)⟩⟩, ⟨.polynomial 68, [21, 87, 24, 84, 83, 39, 66], ⟨268, true, (117289/1000000)⟩⟩, ⟨.polynomial 69, [93, 10, 47, 53, 92, 27, 66], ⟨47, true, (2313/15625)⟩⟩]
def state71 : List Endpoint := [⟨47, true, (2313/15625)⟩, ⟨268, true, (117289/1000000)⟩, ⟨136, true, (168063/1000000)⟩, ⟨678, true, (123633/1000000)⟩, ⟨168, true, (182277/1000000)⟩, ⟨36, true, (31351/200000)⟩, ⟨267, true, (64749/500000)⟩, ⟨46, true, (2707/12500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 72, [89, 55, 83, 31, 19, 52, 68], ⟨269, true, (737/4000)⟩⟩, ⟨.polynomial 23, [26, 56, 25, 80, 83, 24, 69], ⟨789, true, (70351/500000)⟩⟩, ⟨.polynomial 87, [36, 52, 34, 86, 56, 53, 70], ⟨67, true, (169163/1000000)⟩⟩, ⟨.polynomial 88, [37, 80, 35, 28, 57, 11, 71], ⟨78, true, (258221/1000000)⟩⟩, ⟨.polynomial 30, [46, 11, 90], ⟨24, true, (119651/250000)⟩⟩, ⟨.polynomial 103, [10, 12, 15], ⟨34, true, (3293/6250)⟩⟩, ⟨.polynomial 31, [11, 97, 51], ⟨38, true, (382613/1000000)⟩⟩, ⟨.polynomial 32, [7, 20, 86], ⟨14, true, (171287/500000)⟩⟩]
def state72 : List Endpoint := [⟨14, true, (171287/500000)⟩, ⟨38, true, (382613/1000000)⟩, ⟨34, true, (3293/6250)⟩, ⟨24, true, (119651/250000)⟩, ⟨78, true, (258221/1000000)⟩, ⟨67, true, (169163/1000000)⟩, ⟨789, true, (70351/500000)⟩, ⟨269, true, (737/4000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨14, true, (171287/500000)⟩, ⟨38, true, (382613/1000000)⟩, ⟨34, true, (3293/6250)⟩, ⟨24, true, (119651/250000)⟩, ⟨78, true, (258221/1000000)⟩, ⟨67, true, (169163/1000000)⟩, ⟨789, true, (70351/500000)⟩, ⟨269, true, (737/4000)⟩, ⟨47, true, (2313/15625)⟩, ⟨268, true, (117289/1000000)⟩, ⟨136, true, (168063/1000000)⟩, ⟨678, true, (123633/1000000)⟩, ⟨168, true, (182277/1000000)⟩, ⟨267, true, (64749/500000)⟩, ⟨46, true, (2707/12500)⟩, ⟨478, true, (44601/200000)⟩, ⟨469, true, (292343/1000000)⟩, ⟨346, true, (30713/200000)⟩, ⟨137, true, (34999/200000)⟩, ⟨127, true, (192301/1000000)⟩, ⟨17, true, (50771/500000)⟩, ⟨123, true, (67453/500000)⟩, ⟨169, true, (148039/500000)⟩, ⟨146, false, (547287/1000000)⟩, ⟨124, true, (378263/500000)⟩, ⟨39, true, (255887/500000)⟩, ⟨37, true, (162887/500000)⟩, ⟨347, false, (603689/1000000)⟩, ⟨27, true, (22443/125000)⟩, ⟨126, true, (14763/62500)⟩, ⟨26, true, (42261/250000)⟩, ⟨368, true, (66429/500000)⟩, ⟨69, false, (151563/250000)⟩, ⟨467, true, (43391/200000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 29, 30, 38, 39, 41, 45, 46, 48, 49, 50, 53, 55, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 101, [63, 20, 48], ⟨15, true, (143771/500000)⟩⟩, ⟨.polynomial 77, [57, 14, 34], ⟨247, true, (439453/1000000)⟩⟩, ⟨.polynomial 89, [58, 9, 18], ⟨249, true, (569593/1000000)⟩⟩, ⟨.polynomial 104, [16, 12, 14], ⟨278, true, (18521/50000)⟩⟩, ⟨.polynomial 37, [21, 58, 37], ⟨347, true, (2897/6250)⟩⟩, ⟨.polynomial 39, [15, 36, 17], ⟨138, true, (241599/500000)⟩⟩, ⟨.polynomial 41, [55, 21, 53], ⟨148, true, (81801/200000)⟩⟩, ⟨.polynomial 79, [29, 30], ⟨149, true, (137681/1000000)⟩⟩]
def state73 : List Endpoint := [⟨149, true, (137681/1000000)⟩, ⟨148, true, (81801/200000)⟩, ⟨138, true, (241599/500000)⟩, ⟨347, true, (2897/6250)⟩, ⟨278, true, (18521/50000)⟩, ⟨249, true, (569593/1000000)⟩, ⟨247, true, (439453/1000000)⟩, ⟨15, true, (143771/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 46, [7], ⟨13, true, (143771/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [52, 18, 70, 39, 75, 50], ⟨36, false, (15133/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [53, 19, 71, 40, 74, 67, 61], ⟨456, true, (123551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [54, 20, 72, 41, 11, 35, 4], ⟨146, true, (109751/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [55, 21, 73, 42, 20, 10, 27], ⟨467, true, (56291/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [56, 22, 74, 43, 33, 32, 60], ⟨167, true, (112851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [57, 23, 75, 44, 18, 10], ⟨678, true, (62767/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [47, 60, 75, 20, 79, 4, 65], ⟨457, true, (110061/1000000)⟩⟩]
def state74 : List Endpoint := [⟨457, true, (110061/1000000)⟩, ⟨678, true, (62767/500000)⟩, ⟨167, true, (112851/1000000)⟩, ⟨467, true, (56291/250000)⟩, ⟨146, true, (109751/250000)⟩, ⟨456, true, (123551/1000000)⟩, ⟨36, false, (15133/50000)⟩, ⟨13, true, (143771/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 0,4, false⟩, [55, 4, 45, 72, 60, 16], ⟨46, false, (39449/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [56, 5, 46, 73, 59, 57, 79], ⟨69, false, (301459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [57, 6, 47, 74, 57], ⟨126, false, (344491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 7, 48, 75, 77, 74, 13], ⟨368, true, (134401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [59, 8, 49, 76, 17, 12], ⟨469, true, (299897/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, true⟩, [59, 9, 31, 38, 12, 21], ⟨16, true, (104853/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [60, 10, 32, 39, 60], ⟨346, false, (67357/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [61, 72, 41, 18, 61], ⟨137, false, (12799/40000)⟩⟩]
def state75 : List Endpoint := [⟨137, false, (12799/40000)⟩, ⟨346, false, (67357/250000)⟩, ⟨16, true, (104853/500000)⟩, ⟨469, true, (299897/1000000)⟩, ⟨368, true, (134401/1000000)⟩, ⟨126, false, (344491/1000000)⟩, ⟨69, false, (301459/500000)⟩, ⟨46, false, (39449/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [62, 73, 42, 19, 79, 17], ⟨478, true, (226163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [52, 12, 79, 42, 91, 28, 53], ⟨26, true, (87209/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [53, 13, 80, 43, 28, 52], ⟨36, true, (41009/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [54, 14, 81, 44, 48, 51, 46], ⟨126, true, (61317/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [51, 14, 15, 77, 31, 93, 2], ⟨27, true, (186347/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [52, 15, 16, 78, 29, 7], ⟨17, true, (53137/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [53, 16, 17, 79, 68, 7], ⟨347, false, (592603/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [65, 37, 77, 78, 22, 32, 56], ⟨37, true, (165289/500000)⟩⟩]
def state76 : List Endpoint := [⟨37, true, (165289/500000)⟩, ⟨347, false, (592603/1000000)⟩, ⟨17, true, (53137/500000)⟩, ⟨27, true, (186347/1000000)⟩, ⟨126, true, (61317/250000)⟩, ⟨36, true, (41009/250000)⟩, ⟨26, true, (87209/500000)⟩, ⟨478, true, (226163/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨37, true, (165289/500000)⟩, ⟨347, false, (592603/1000000)⟩, ⟨17, true, (53137/500000)⟩, ⟨27, true, (186347/1000000)⟩, ⟨126, true, (61317/250000)⟩, ⟨36, true, (41009/250000)⟩, ⟨26, true, (87209/500000)⟩, ⟨478, true, (226163/1000000)⟩, ⟨137, false, (12799/40000)⟩, ⟨469, true, (299897/1000000)⟩, ⟨368, true, (134401/1000000)⟩, ⟨126, false, (344491/1000000)⟩, ⟨69, false, (301459/500000)⟩, ⟨46, false, (39449/100000)⟩, ⟨457, true, (110061/1000000)⟩, ⟨678, true, (62767/500000)⟩, ⟨167, true, (112851/1000000)⟩, ⟨467, true, (56291/250000)⟩, ⟨146, true, (109751/250000)⟩, ⟨36, false, (15133/50000)⟩, ⟨13, true, (143771/500000)⟩, ⟨47, true, (2313/15625)⟩, ⟨136, true, (168063/1000000)⟩, ⟨168, true, (182277/1000000)⟩, ⟨46, true, (2707/12500)⟩, ⟨346, true, (30713/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 40, 42, 44, 46, 49, 67, 68, 69, 70, 71, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 93, [6, 24, 44], ⟨24, true, (241989/500000)⟩⟩, ⟨.polynomial 80, [6, 25, 26], ⟨34, true, (534161/1000000)⟩⟩, ⟨.polynomial 50, [2, 50, 42], ⟨39, true, (258289/500000)⟩⟩, ⟨.polynomial 94, [24, 5, 40], ⟨14, true, (173653/500000)⟩⟩, ⟨.polynomial 53, [48, 8, 22], ⟨124, true, (97159/125000)⟩⟩, ⟨.polynomial 53, [35, 49, 9], ⟨146, false, (538227/1000000)⟩⟩, ⟨.polynomial 96, [31, 28, 24], ⟨134, true, (95079/125000)⟩⟩, ⟨.polynomial 81, [32, 49, 24], ⟨347, true, (471729/1000000)⟩⟩]
def state77 : List Endpoint := [⟨347, true, (471729/1000000)⟩, ⟨134, true, (95079/125000)⟩, ⟨146, false, (538227/1000000)⟩, ⟨124, true, (97159/125000)⟩, ⟨14, true, (173653/500000)⟩, ⟨39, true, (258289/500000)⟩, ⟨34, true, (534161/1000000)⟩, ⟨24, true, (241989/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 106, [33, 49, 17], ⟨349, true, (273231/500000)⟩⟩, ⟨.polynomial 55, [31, 19, 32], ⟨138, true, (484741/1000000)⟩⟩, ⟨.polynomial 57, [52, 20, 25], ⟨378, true, (70587/200000)⟩⟩, ⟨.polynomial 107, [5, 48, 27], ⟨467, false, (41547/125000)⟩⟩, ⟨.polynomial 59, [49, 19, 47], ⟨148, true, (412163/1000000)⟩⟩, ⟨.polynomial 61, [65, 35, 33, 60, 32], ⟨123, true, (34999/250000)⟩⟩, ⟨.polynomial 82, [66, 56, 14, 61, 33], ⟨237, true, (26031/200000)⟩⟩, ⟨.polynomial 102, [13, 57, 15, 40, 16], ⟨36, true, (169493/1000000)⟩⟩]
def state78 : List Endpoint := [⟨36, true, (169493/1000000)⟩, ⟨237, true, (26031/200000)⟩, ⟨123, true, (34999/250000)⟩, ⟨148, true, (412163/1000000)⟩, ⟨467, false, (41547/125000)⟩, ⟨378, true, (70587/200000)⟩, ⟨138, true, (484741/1000000)⟩, ⟨349, true, (273231/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 7, [2, 59, 62, 9, 43], ⟨234, true, (30347/250000)⟩⟩, ⟨.polynomial 108, [15, 4, 13, 60, 46], ⟨48, true, (144017/500000)⟩⟩, ⟨.polynomial 9, [1, 5, 13, 61, 47], ⟨248, true, (139553/1000000)⟩⟩, ⟨.polynomial 105, [39, 37, 15, 41, 48], ⟨16, true, (210613/1000000)⟩⟩, ⟨.polynomial 83, [40, 7, 16, 10, 49], ⟨18, true, (327289/1000000)⟩⟩, ⟨.polynomial 97, [17, 37, 1, 58, 15], ⟨17, true, (109211/1000000)⟩⟩, ⟨.polynomial 65, [17, 38, 26, 59, 16], ⟨127, true, (205351/1000000)⟩⟩, ⟨.polynomial 66, [16, 39, 45, 60, 17], ⟨137, true, (94261/500000)⟩⟩]
def state79 : List Endpoint := [⟨137, true, (94261/500000)⟩, ⟨127, true, (205351/1000000)⟩, ⟨17, true, (109211/1000000)⟩, ⟨18, true, (327289/1000000)⟩, ⟨16, true, (210613/1000000)⟩, ⟨248, true, (139553/1000000)⟩, ⟨48, true, (144017/500000)⟩, ⟨234, true, (30347/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 84, [71, 42, 68, 46, 35], ⟨346, true, (32777/200000)⟩⟩, ⟨.polynomial 109, [0, 41, 67, 43, 13], ⟨136, true, (89239/500000)⟩⟩, ⟨.polynomial 85, [18, 61, 15, 63, 34], ⟨478, true, (119843/500000)⟩⟩, ⟨.polynomial 13, [20, 76, 14, 11, 70, 7, 54], ⟨46, true, (232151/1000000)⟩⟩, ⟨.polynomial 15, [8, 9, 77, 23, 7, 72, 61], ⟨168, true, (11967/62500)⟩⟩, ⟨.polynomial 68, [16, 76, 19, 73, 72, 33, 58], ⟨268, true, (121189/1000000)⟩⟩, ⟨.polynomial 69, [81, 6, 44, 50, 80, 23, 58], ⟨47, true, (154167/1000000)⟩⟩, ⟨.polynomial 110, [30, 73, 75, 31, 3, 16, 32], ⟨26, true, (8941/50000)⟩⟩]
def state80 : List Endpoint := [⟨26, true, (8941/50000)⟩, ⟨47, true, (154167/1000000)⟩, ⟨268, true, (121189/1000000)⟩, ⟨168, true, (11967/62500)⟩, ⟨46, true, (232151/1000000)⟩, ⟨478, true, (119843/500000)⟩, ⟨136, true, (89239/500000)⟩, ⟨346, true, (32777/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 19, [27, 74, 50, 17, 76, 8, 33], ⟨126, true, (123993/500000)⟩⟩, ⟨.polynomial 111, [46, 59, 82, 24, 15, 74, 30], ⟨468, false, (376691/1000000)⟩⟩, ⟨.polynomial 87, [32, 50, 30, 76, 54, 51, 63], ⟨67, true, (44873/250000)⟩⟩, ⟨.polynomial 74, [18, 51, 30, 77, 21, 52, 64], ⟨267, true, (8379/62500)⟩⟩, ⟨.polynomial 30, [4, 8, 80], ⟨24, true, (503971/1000000)⟩⟩, ⟨.polynomial 103, [21, 9, 12], ⟨34, true, (565529/1000000)⟩⟩, ⟨.polynomial 31, [22, 87, 48], ⟨38, true, (198447/500000)⟩⟩, ⟨.polynomial 32, [8, 17, 76], ⟨14, true, (178189/500000)⟩⟩]
def state81 : List Endpoint := [⟨14, true, (178189/500000)⟩, ⟨38, true, (198447/500000)⟩, ⟨34, true, (565529/1000000)⟩, ⟨24, true, (503971/1000000)⟩, ⟨267, true, (8379/62500)⟩, ⟨67, true, (44873/250000)⟩, ⟨468, false, (376691/1000000)⟩, ⟨126, true, (123993/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨14, true, (178189/500000)⟩, ⟨38, true, (198447/500000)⟩, ⟨34, true, (565529/1000000)⟩, ⟨24, true, (503971/1000000)⟩, ⟨267, true, (8379/62500)⟩, ⟨67, true, (44873/250000)⟩, ⟨468, false, (376691/1000000)⟩, ⟨126, true, (123993/500000)⟩, ⟨26, true, (8941/50000)⟩, ⟨47, true, (154167/1000000)⟩, ⟨268, true, (121189/1000000)⟩, ⟨168, true, (11967/62500)⟩, ⟨46, true, (232151/1000000)⟩, ⟨478, true, (119843/500000)⟩, ⟨136, true, (89239/500000)⟩, ⟨346, true, (32777/200000)⟩, ⟨137, true, (94261/500000)⟩, ⟨127, true, (205351/1000000)⟩, ⟨17, true, (109211/1000000)⟩, ⟨123, true, (34999/250000)⟩, ⟨37, true, (165289/500000)⟩, ⟨347, false, (592603/1000000)⟩, ⟨27, true, (186347/1000000)⟩, ⟨368, true, (134401/1000000)⟩, ⟨69, false, (301459/500000)⟩, ⟨467, true, (56291/250000)⟩, ⟨146, true, (109751/250000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 26, 40, 41, 43, 50, 52, 57, 58, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 101, [47, 18, 35], ⟨15, true, (295211/1000000)⟩⟩, ⟨.polynomial 112, [42, 8, 27], ⟨124, true, (77999/100000)⟩⟩, ⟨.polynomial 77, [43, 6, 27], ⟨247, true, (113057/250000)⟩⟩, ⟨.polynomial 113, [18, 17, 29], ⟨134, true, (781367/1000000)⟩⟩, ⟨.polynomial 113, [33, 19, 18], ⟨146, false, (133533/250000)⟩⟩, ⟨.polynomial 37, [20, 44, 30], ⟨347, true, (482049/1000000)⟩⟩, ⟨.polynomial 39, [20, 29, 17], ⟨138, true, (504351/1000000)⟩⟩, ⟨.polynomial 114, [2, 13, 18], ⟨148, false, (719351/1000000)⟩⟩]
def state82 : List Endpoint := [⟨148, false, (719351/1000000)⟩, ⟨138, true, (504351/1000000)⟩, ⟨347, true, (482049/1000000)⟩, ⟨146, false, (133533/250000)⟩, ⟨134, true, (781367/1000000)⟩, ⟨247, true, (113057/250000)⟩, ⟨124, true, (77999/100000)⟩, ⟨15, true, (295211/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 41, [44, 21, 42], ⟨148, true, (212843/500000)⟩⟩, ⟨.polynomial 46, [8], ⟨13, true, (295211/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [42, 20, 56, 18, 59, 41], ⟨36, false, (298581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [43, 21, 57, 19, 59, 53, 49], ⟨456, true, (62081/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [44, 22, 58, 20, 12, 10, 3], ⟨146, true, (456807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 23, 59, 21, 22, 10, 26], ⟨467, true, (9503/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [46, 24, 60, 22, 32, 31, 48], ⟨167, true, (117071/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [39, 48, 60, 20, 63, 3, 52], ⟨457, true, (441/4000)⟩⟩]
def state83 : List Endpoint := [⟨457, true, (441/4000)⟩, ⟨167, true, (117071/1000000)⟩, ⟨467, true, (9503/40000)⟩, ⟨146, true, (456807/1000000)⟩, ⟨456, true, (62081/500000)⟩, ⟨36, false, (298581/1000000)⟩, ⟨13, true, (295211/1000000)⟩, ⟨148, true, (212843/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [46, 3, 23, 57, 46], ⟨126, false, (10209/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,1, false⟩, [47, 4, 24, 58, 36, 46], ⟨136, false, (10149/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 5, 25, 59, 61, 58, 11], ⟨368, true, (68323/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, true⟩, [48, 6, 33, 34, 9, 19], ⟨16, true, (28303/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [49, 7, 34, 35, 49], ⟨346, false, (24121/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [50, 57, 37, 15, 61, 12], ⟨478, true, (243983/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [43, 8, 61, 37, 71, 25, 44], ⟨26, true, (18331/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [44, 9, 62, 38, 25, 43], ⟨36, true, (45043/250000)⟩⟩]
def state84 : List Endpoint := [⟨36, true, (45043/250000)⟩, ⟨26, true, (18331/100000)⟩, ⟨478, true, (243983/1000000)⟩, ⟨346, false, (24121/100000)⟩, ⟨16, true, (28303/125000)⟩, ⟨368, true, (68323/500000)⟩, ⟨136, false, (10149/40000)⟩, ⟨126, false, (10209/31250)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [45, 10, 63, 39, 43, 22, 41], ⟨126, true, (258507/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [20, 10, 11, 61, 25, 5], ⟨17, true, (58767/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [21, 11, 12, 62, 55, 5], ⟨347, false, (573773/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [22, 12, 13, 63, 23, 41], ⟨137, true, (40467/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [20, 62, 6, 64, 30, 18, 29], ⟨37, true, (42913/125000)⟩⟩, ⟨.polynomial 93, [6, 41, 70], ⟨24, true, (508461/1000000)⟩⟩, ⟨.polynomial 80, [6, 42, 45], ⟨34, true, (36013/62500)⟩⟩, ⟨.polynomial 94, [40, 5, 67], ⟨14, true, (364701/1000000)⟩⟩]
def state85 : List Endpoint := [⟨14, true, (364701/1000000)⟩, ⟨34, true, (36013/62500)⟩, ⟨24, true, (508461/1000000)⟩, ⟨37, true, (42913/125000)⟩, ⟨137, true, (40467/200000)⟩, ⟨347, false, (573773/1000000)⟩, ⟨17, true, (58767/500000)⟩, ⟨126, true, (258507/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨14, true, (364701/1000000)⟩, ⟨34, true, (36013/62500)⟩, ⟨24, true, (508461/1000000)⟩, ⟨37, true, (42913/125000)⟩, ⟨137, true, (40467/200000)⟩, ⟨347, false, (573773/1000000)⟩, ⟨126, true, (258507/1000000)⟩, ⟨478, true, (243983/1000000)⟩, ⟨368, true, (68323/500000)⟩, ⟨136, false, (10149/40000)⟩, ⟨126, false, (10209/31250)⟩, ⟨457, true, (441/4000)⟩, ⟨167, true, (117071/1000000)⟩, ⟨146, true, (456807/1000000)⟩, ⟨36, false, (298581/1000000)⟩, ⟨13, true, (295211/1000000)⟩, ⟨168, true, (11967/62500)⟩, ⟨136, true, (89239/500000)⟩, ⟨346, true, (32777/200000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 7, 10, 13, 14, 15, 16, 17, 19, 21, 22, 43, 46, 47, 59, 60, 61, 62, 64, 66, 68, 71, 72, 73, 76, 78, 79, 80, 81] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 53, [28, 6, 13], ⟨124, true, (404157/500000)⟩⟩, ⟨.polynomial 53, [23, 29, 7], ⟨146, false, (131247/250000)⟩⟩, ⟨.polynomial 96, [20, 19, 15], ⟨134, true, (79917/100000)⟩⟩, ⟨.polynomial 55, [20, 11, 19], ⟨138, true, (126649/250000)⟩⟩, ⟨.polynomial 107, [2, 29, 16], ⟨467, false, (314917/1000000)⟩⟩, ⟨.polynomial 59, [30, 12, 29], ⟨148, true, (429983/1000000)⟩⟩, ⟨.polynomial 61, [39, 23, 21, 35, 20], ⟨123, true, (147541/1000000)⟩⟩, ⟨.polynomial 82, [40, 33, 10, 36, 21], ⟨237, true, (135897/1000000)⟩⟩]
def state86 : List Endpoint := [⟨237, true, (135897/1000000)⟩, ⟨123, true, (147541/1000000)⟩, ⟨148, true, (429983/1000000)⟩, ⟨467, false, (314917/1000000)⟩, ⟨138, true, (126649/250000)⟩, ⟨134, true, (79917/100000)⟩, ⟨146, false, (131247/250000)⟩, ⟨124, true, (404157/500000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 102, [9, 34, 11, 26, 13], ⟨36, true, (191451/1000000)⟩⟩, ⟨.polynomial 115, [6, 35, 27, 13, 14], ⟨136, true, (7493/40000)⟩⟩, ⟨.polynomial 105, [25, 23, 10, 0, 31], ⟨16, true, (1159/5000)⟩⟩, ⟨.polynomial 97, [11, 23, 0, 36, 9], ⟨17, true, (12239/100000)⟩⟩, ⟨.polynomial 65, [11, 24, 18, 37, 10], ⟨127, true, (45209/200000)⟩⟩, ⟨.polynomial 66, [10, 25, 3, 38, 11], ⟨137, true, (52849/250000)⟩⟩, ⟨.polynomial 84, [43, 27, 42, 4, 24], ⟨346, true, (22921/125000)⟩⟩, ⟨.polynomial 109, [0, 27, 41, 28, 10], ⟨136, true, (203069/1000000)⟩⟩]
def state87 : List Endpoint := [⟨136, true, (203069/1000000)⟩, ⟨346, true, (22921/125000)⟩, ⟨137, true, (52849/250000)⟩, ⟨127, true, (45209/200000)⟩, ⟨17, true, (12239/100000)⟩, ⟨16, true, (1159/5000)⟩, ⟨136, true, (7493/40000)⟩, ⟨36, true, (191451/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 109, [1, 28, 42, 29, 25], ⟨467, true, (50409/200000)⟩⟩, ⟨.polynomial 13, [14, 47, 11, 8, 44, 6, 36], ⟨46, true, (129131/500000)⟩⟩, ⟨.polynomial 116, [3, 5, 1, 11, 44, 17, 23], ⟨126, true, (134033/500000)⟩⟩, ⟨.polynomial 68, [13, 48, 15, 47, 46, 0, 40], ⟨268, true, (63909/500000)⟩⟩, ⟨.polynomial 69, [52, 6, 31, 35, 51, 17, 40], ⟨47, true, (32763/200000)⟩⟩, ⟨.polynomial 70, [46, 29, 45, 6, 15, 47, 30], ⟨478, true, (137451/500000)⟩⟩, ⟨.polynomial 110, [24, 48, 50, 25, 4, 14, 27], ⟨26, true, (199227/1000000)⟩⟩, ⟨.polynomial 19, [22, 49, 36, 15, 51, 9, 28], ⟨126, true, (273473/1000000)⟩⟩]
def state88 : List Endpoint := [⟨126, true, (273473/1000000)⟩, ⟨26, true, (199227/1000000)⟩, ⟨478, true, (137451/500000)⟩, ⟨47, true, (32763/200000)⟩, ⟨268, true, (63909/500000)⟩, ⟨126, true, (134033/500000)⟩, ⟨46, true, (129131/500000)⟩, ⟨467, true, (50409/200000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨126, true, (273473/1000000)⟩, ⟨26, true, (199227/1000000)⟩, ⟨478, true, (137451/500000)⟩, ⟨47, true, (32763/200000)⟩, ⟨268, true, (63909/500000)⟩, ⟨136, true, (203069/1000000)⟩, ⟨346, true, (22921/125000)⟩, ⟨17, true, (12239/100000)⟩, ⟨146, true, (456807/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨28, false, (28362381687/55000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 8, 9, 12, 37, 45, 47, 48, 49, 52, 54] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 32, [3, 7, 12], ⟨14, true, (75841/200000)⟩⟩, ⟨.polynomial 112, [14, 1, 9], ⟨124, true, (10291/12500)⟩⟩, ⟨.polynomial 113, [11, 8, 7], ⟨146, false, (245029/500000)⟩⟩, ⟨.polynomial 41, [15, 5, 14], ⟨148, true, (230451/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [14, 8, 18, 5, 3, 2, 0], ⟨146, true, (245427/500000)⟩⟩]
def state89 : List Endpoint := [⟨146, true, (245427/500000)⟩, ⟨148, true, (230451/500000)⟩, ⟨146, false, (245029/500000)⟩, ⟨124, true, (10291/12500)⟩, ⟨14, true, (75841/200000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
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
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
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
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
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
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  exact false_of_endpoints (index := areaIndex (4,1,6))
    (l := 0) (u := 2) (low := (245427/500000)) (high := (245029/500000))
    hstate89 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmppp
