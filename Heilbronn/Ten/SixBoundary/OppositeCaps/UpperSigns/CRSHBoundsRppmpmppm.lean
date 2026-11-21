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

/-! The scalar contradiction of the CR/SH route BoundsRppmpmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmppm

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (6,9,2) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 3, false, true⟩]) ht17 (by rfl)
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
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,4,9) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26007627453/31500500000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (21586590322219/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21586590322219/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(1,[36, 689]), (-1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(-1,[346, 89]), (1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 51, 37], ⟨36, false, (353389/1000000)⟩⟩, ⟨.polynomial 1, [67, 57, 66, 63, 17], ⟨13, true, (109763/1000000)⟩⟩, ⟨.polynomial 2, [68, 46, 0, 49, 17], ⟨123, true, (57583/500000)⟩⟩, ⟨.polynomial 3, [65, 45, 63, 48, 18], ⟨358, true, (50977/500000)⟩⟩, ⟨.polynomial 4, [48, 40, 47, 43, 11], ⟨136, true, (137/1250)⟩⟩, ⟨.polynomial 5, [68, 32, 63, 47, 13], ⟨48, true, (69553/500000)⟩⟩, ⟨.polynomial 6, [71, 50, 64, 3, 15], ⟨13, true, (22059/200000)⟩⟩, ⟨.polynomial 7, [51, 31, 46, 39, 13], ⟨149, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (2259/20000)⟩, ⟨13, true, (22059/200000)⟩, ⟨48, true, (69553/500000)⟩, ⟨136, true, (137/1250)⟩, ⟨358, true, (50977/500000)⟩, ⟨123, true, (57583/500000)⟩, ⟨13, true, (109763/1000000)⟩, ⟨36, false, (353389/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 27, 48, 36, 10], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [60, 45, 59, 46, 8], ⟨689, true, (97897/1000000)⟩⟩, ⟨.polynomial 10, [54, 61, 37, 71, 52, 63, 15], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 11, [58, 63, 55, 75, 8, 68, 20], ⟨37, true, (115459/1000000)⟩⟩, ⟨.polynomial 12, [55, 60, 48, 6, 53, 63, 26], ⟨469, true, (120193/1000000)⟩⟩, ⟨.polynomial 13, [72, 4, 44, 6, 68, 57, 19], ⟨47, true, (2183/20000)⟩⟩, ⟨.polynomial 14, [42, 47, 33, 55, 41, 48, 18], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 15, [77, 43, 70, 59, 3, 47, 27], ⟨357, true, (6831/40000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (6831/40000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨47, true, (2183/20000)⟩, ⟨469, true, (120193/1000000)⟩, ⟨37, true, (115459/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨689, true, (97897/1000000)⟩, ⟨137, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [0, 43, 51, 48, 12, 44, 24], ⟨578, true, (104491/1000000)⟩⟩, ⟨.polynomial 17, [52, 9, 50, 45, 51, 44, 25], ⟨789, true, (95159/1000000)⟩⟩, ⟨.polynomial 18, [80, 38, 74, 56, 11, 41, 24], ⟨67, true, (98111/1000000)⟩⟩, ⟨.polynomial 19, [63, 70, 77, 56, 12, 45, 34], ⟨168, true, (381/3125)⟩⟩, ⟨.polynomial 20, [82, 39, 76, 55, 13, 3, 26], ⟨78, true, (158763/1000000)⟩⟩, ⟨.polynomial 21, [66, 39, 53, 55, 65, 43, 27], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 22, [8, 74, 50], ⟨14, true, (5903/20000)⟩⟩, ⟨.polynomial 23, [9, 72, 1], ⟨49, true, (60399/200000)⟩⟩]
def state2 : List Endpoint := [⟨49, true, (60399/200000)⟩, ⟨14, true, (5903/20000)⟩, ⟨479, true, (19969/200000)⟩, ⟨78, true, (158763/1000000)⟩, ⟨168, true, (381/3125)⟩, ⟨67, true, (98111/1000000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨578, true, (104491/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [3, 73, 6], ⟨89, true, (173461/500000)⟩⟩, ⟨.polynomial 25, [33, 16, 53], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 26, [69, 62, 13], ⟨349, true, (306193/1000000)⟩⟩, ⟨.polynomial 27, [22, 64, 7], ⟨138, true, (8113/25000)⟩⟩, ⟨.polynomial 28, [65, 64, 18], ⟨389, true, (283897/1000000)⟩⟩, ⟨.polynomial 29, [57, 14, 48], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 30, [55, 13, 49], ⟨158, true, (290491/1000000)⟩⟩, ⟨.polynomial 31, [1, 31], ⟨489, true, (97267/1000000)⟩⟩]
def state3 : List Endpoint := [⟨489, true, (97267/1000000)⟩, ⟨158, true, (290491/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨389, true, (283897/1000000)⟩, ⟨138, true, (8113/25000)⟩, ⟨349, true, (306193/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨89, true, (173461/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨489, true, (97267/1000000)⟩, ⟨158, true, (290491/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨389, true, (283897/1000000)⟩, ⟨138, true, (8113/25000)⟩, ⟨349, true, (306193/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨89, true, (173461/500000)⟩, ⟨49, true, (60399/200000)⟩, ⟨14, true, (5903/20000)⟩, ⟨168, true, (381/3125)⟩, ⟨67, true, (98111/1000000)⟩, ⟨357, true, (6831/40000)⟩, ⟨47, true, (2183/20000)⟩, ⟨46, true, (71839/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨358, true, (50977/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 18, 21, 23, 24, 28, 32, 33, 34, 35, 36, 38, 40, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 56, 57, 58, 60, 61, 62, 64, 66, 68, 69, 70, 74, 75, 76, 77, 78, 79, 81, 83, 84, 86, 87, 88, 91, 92, 93, 94, 98] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [57], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 33, [49], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [31, 46, 55, 62, 30, 27], ⟨69, false, (179741/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [32, 47, 56, 63, 61, 52, 43], ⟨456, true, (14021/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [33, 48, 57, 64, 13, 52, 6], ⟨146, true, (7291/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [34, 49, 58, 65, 13, 10, 5], ⟨469, true, (42147/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [35, 50, 59, 66, 13, 9], ⟨689, true, (27191/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [34, 45, 61, 20, 62, 46, 42], ⟨579, true, (28993/250000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (28993/250000)⟩, ⟨689, true, (27191/250000)⟩, ⟨469, true, (42147/250000)⟩, ⟨146, true, (7291/20000)⟩, ⟨456, true, (14021/125000)⟩, ⟨69, false, (179741/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [35, 46, 62, 21, 61, 45, 18], ⟨678, true, (12149/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [35, 45, 63, 65, 23, 5, 4], ⟨467, true, (152171/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 41, 62, 21, 68, 6, 49], ⟨457, true, (52957/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 1, 56, 58, 59, 26], ⟨136, true, (114149/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [35, 48, 27, 24, 58, 52, 14], ⟨478, true, (1331/10000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [35, 45, 55, 28, 30, 14, 47], ⟨578, true, (4833/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [34, 47, 1, 52, 38, 60], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [35, 48, 2, 53, 63, 19], ⟨137, true, (25159/200000)⟩⟩]
def state5 : List Endpoint := [⟨137, true, (25159/200000)⟩, ⟨347, false, (1297/2000)⟩, ⟨578, true, (4833/40000)⟩, ⟨478, true, (1331/10000)⟩, ⟨136, true, (114149/1000000)⟩, ⟨457, true, (52957/500000)⟩, ⟨467, true, (152171/1000000)⟩, ⟨678, true, (12149/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [35, 49, 2, 52, 77, 15, 75], ⟨37, true, (153939/500000)⟩⟩, ⟨.polynomial 34, [0, 69, 59], ⟨39, true, (246939/500000)⟩⟩, ⟨.polynomial 35, [74, 70, 10], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 36, [66, 64, 9], ⟨347, true, (338171/1000000)⟩⟩, ⟨.polynomial 37, [67, 63, 14], ⟨349, true, (88647/250000)⟩⟩, ⟨.polynomial 38, [9, 65, 31], ⟨138, true, (329069/1000000)⟩⟩, ⟨.polynomial 39, [6, 64, 54], ⟨139, true, (62359/200000)⟩⟩, ⟨.polynomial 40, [68, 67, 14], ⟨378, true, (35399/125000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (35399/125000)⟩, ⟨139, true, (62359/200000)⟩, ⟨138, true, (329069/1000000)⟩, ⟨349, true, (88647/250000)⟩, ⟨347, true, (338171/1000000)⟩, ⟨59, true, (75493/250000)⟩, ⟨39, true, (246939/500000)⟩, ⟨37, true, (153939/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨378, true, (35399/125000)⟩, ⟨139, true, (62359/200000)⟩, ⟨138, true, (329069/1000000)⟩, ⟨349, true, (88647/250000)⟩, ⟨347, true, (338171/1000000)⟩, ⟨59, true, (75493/250000)⟩, ⟨39, true, (246939/500000)⟩, ⟨37, true, (153939/500000)⟩, ⟨137, true, (25159/200000)⟩, ⟨347, false, (1297/2000)⟩, ⟨478, true, (1331/10000)⟩, ⟨457, true, (52957/500000)⟩, ⟨579, true, (28993/250000)⟩, ⟨689, true, (27191/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨14, true, (5903/20000)⟩, ⟨149, true, (2259/20000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 16, 17, 22, 23, 33, 40, 42, 44, 45, 47, 48, 51, 53, 54, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 86] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 41, [37, 36, 13], ⟨389, true, (73691/250000)⟩⟩, ⟨.polynomial 42, [32, 11, 28], ⟨148, true, (3191/10000)⟩⟩, ⟨.polynomial 43, [52, 38, 8, 39, 22], ⟨36, true, (10417/100000)⟩⟩, ⟨.polynomial 44, [44, 41, 43, 11, 12], ⟨136, true, (23513/200000)⟩⟩, ⟨.polynomial 45, [37, 21, 36, 2, 18], ⟨489, true, (131309/1000000)⟩⟩, ⟨.polynomial 7, [46, 33, 6, 39, 26], ⟨149, true, (117571/1000000)⟩⟩, ⟨.polynomial 8, [47, 33, 8, 37, 25], ⟨137, true, (126357/1000000)⟩⟩, ⟨.polynomial 13, [56, 0, 18, 22, 55, 48, 28], ⟨47, true, (66193/500000)⟩⟩]
def state7 : List Endpoint := [⟨47, true, (66193/500000)⟩, ⟨137, true, (126357/1000000)⟩, ⟨149, true, (117571/1000000)⟩, ⟨489, true, (131309/1000000)⟩, ⟨136, true, (23513/200000)⟩, ⟨36, true, (10417/100000)⟩, ⟨148, true, (3191/10000)⟩, ⟨389, true, (73691/250000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [57, 9, 40, 23, 13, 49, 29], ⟨49, true, (330481/1000000)⟩⟩, ⟨.polynomial 15, [60, 40, 57, 50, 16, 43, 32], ⟨357, true, (40467/200000)⟩⟩, ⟨.polynomial 17, [10, 4, 9, 41, 45, 8, 32], ⟨789, true, (1289/12500)⟩⟩, ⟨.polynomial 19, [52, 57, 27, 48, 26, 41, 36], ⟨168, true, (35681/250000)⟩⟩, ⟨.polynomial 47, [15, 58, 3, 49, 18, 42, 37], ⟨689, true, (26537/200000)⟩⟩, ⟨.polynomial 21, [55, 39, 47, 48, 54, 25, 34], ⟨479, true, (59017/500000)⟩⟩, ⟨.polynomial 48, [11, 60, 51], ⟨38, true, (29017/100000)⟩⟩, ⟨.polynomial 22, [7, 62, 46], ⟨14, true, (159193/500000)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (159193/500000)⟩, ⟨38, true, (29017/100000)⟩, ⟨479, true, (59017/500000)⟩, ⟨689, true, (26537/200000)⟩, ⟨168, true, (35681/250000)⟩, ⟨789, true, (1289/12500)⟩, ⟨357, true, (40467/200000)⟩, ⟨49, true, (330481/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 23, [8, 61, 2], ⟨49, true, (17171/50000)⟩⟩, ⟨.polynomial 27, [13, 54, 5], ⟨138, true, (353289/1000000)⟩⟩, ⟨.polynomial 28, [55, 54, 5], ⟨389, true, (63737/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [43, 56, 65, 16, 11, 23, 29], ⟨467, true, (42001/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [44, 57, 66, 17, 3, 23, 15], ⟨469, true, (206377/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [44, 52, 68, 13, 26, 53, 49], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [45, 53, 69, 14, 68, 52, 10], ⟨678, true, (50871/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [32, 3, 61, 63, 64, 16], ⟨136, true, (23529/200000)⟩⟩]
def state9 : List Endpoint := [⟨136, true, (23529/200000)⟩, ⟨678, true, (50871/500000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨469, true, (206377/1000000)⟩, ⟨467, true, (42001/250000)⟩, ⟨389, true, (63737/200000)⟩, ⟨138, true, (353289/1000000)⟩, ⟨49, true, (17171/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 53, 17, 14, 63, 57, 22], ⟨478, true, (72597/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [45, 12, 61, 62, 10, 31], ⟨36, true, (26419/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [45, 53, 1, 57, 67, 8], ⟨137, true, (32337/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [45, 16, 53, 54, 42, 12, 33], ⟨37, true, (309467/1000000)⟩⟩, ⟨.polynomial 0, [2, 74, 65], ⟨38, true, (72919/250000)⟩⟩, ⟨.polynomial 34, [1, 74, 64], ⟨39, true, (495467/1000000)⟩⟩, ⟨.polynomial 35, [78, 75, 8], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 37, [71, 67, 10], ⟨349, true, (392377/1000000)⟩⟩]
def state10 : List Endpoint := [⟨349, true, (392377/1000000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨39, true, (495467/1000000)⟩, ⟨38, true, (72919/250000)⟩, ⟨37, true, (309467/1000000)⟩, ⟨137, true, (32337/250000)⟩, ⟨36, true, (26419/250000)⟩, ⟨478, true, (72597/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨349, true, (392377/1000000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨39, true, (495467/1000000)⟩, ⟨38, true, (72919/250000)⟩, ⟨37, true, (309467/1000000)⟩, ⟨137, true, (32337/250000)⟩, ⟨478, true, (72597/500000)⟩, ⟨136, true, (23529/200000)⟩, ⟨678, true, (50871/500000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨389, true, (63737/200000)⟩, ⟨49, true, (17171/50000)⟩, ⟨14, true, (159193/500000)⟩, ⟨168, true, (35681/250000)⟩, ⟨149, true, (117571/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨457, true, (52957/500000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 15, 16, 20, 26, 41, 43, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 38, [7, 38, 13], ⟨138, true, (353369/1000000)⟩⟩, ⟨.polynomial 39, [6, 37, 28], ⟨139, true, (78837/250000)⟩⟩, ⟨.polynomial 40, [41, 40, 10], ⟨378, true, (143871/500000)⟩⟩, ⟨.polynomial 42, [35, 9, 31], ⟨148, true, (165597/500000)⟩⟩, ⟨.polynomial 43, [7, 41, 6, 42, 25], ⟨36, true, (106093/1000000)⟩⟩, ⟨.polynomial 44, [47, 44, 46, 10, 20], ⟨136, true, (59037/500000)⟩⟩, ⟨.polynomial 45, [40, 20, 39, 2, 23], ⟨489, true, (136389/1000000)⟩⟩, ⟨.polynomial 7, [49, 36, 5, 42, 29], ⟨149, true, (118071/1000000)⟩⟩]
def state11 : List Endpoint := [⟨149, true, (118071/1000000)⟩, ⟨489, true, (136389/1000000)⟩, ⟨136, true, (59037/500000)⟩, ⟨36, true, (106093/1000000)⟩, ⟨148, true, (165597/500000)⟩, ⟨378, true, (143871/500000)⟩, ⟨139, true, (78837/250000)⟩, ⟨138, true, (353369/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 8, [50, 36, 7, 40, 28], ⟨137, true, (64679/500000)⟩⟩, ⟨.polynomial 13, [59, 0, 25, 27, 58, 51, 31], ⟨47, true, (132981/1000000)⟩⟩, ⟨.polynomial 15, [61, 42, 59, 52, 14, 45, 34], ⟨357, true, (50649/250000)⟩⟩, ⟨.polynomial 17, [8, 3, 21, 43, 47, 7, 34], ⟨789, true, (26929/250000)⟩⟩, ⟨.polynomial 19, [54, 59, 24, 50, 30, 43, 38], ⟨168, true, (7267/50000)⟩⟩, ⟨.polynomial 47, [13, 60, 24, 51, 15, 44, 39], ⟨689, true, (138573/1000000)⟩⟩, ⟨.polynomial 21, [57, 41, 49, 50, 56, 23, 36], ⟨479, true, (3007/25000)⟩⟩, ⟨.polynomial 48, [10, 62, 53], ⟨38, true, (292093/1000000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (292093/1000000)⟩, ⟨479, true, (3007/25000)⟩, ⟨689, true, (138573/1000000)⟩, ⟨168, true, (7267/50000)⟩, ⟨789, true, (26929/250000)⟩, ⟨357, true, (50649/250000)⟩, ⟨47, true, (132981/1000000)⟩, ⟨137, true, (64679/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [6, 64, 48], ⟨14, true, (318981/1000000)⟩⟩, ⟨.polynomial 23, [7, 63, 2], ⟨49, true, (346261/1000000)⟩⟩, ⟨.polynomial 27, [12, 56, 5], ⟨138, true, (178207/500000)⟩⟩, ⟨.polynomial 28, [57, 56, 5], ⟨389, true, (324573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [45, 58, 67, 15, 2, 20, 13], ⟨469, true, (216711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 53, 69, 11, 22, 54, 50], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [46, 54, 70, 12, 69, 53, 9], ⟨678, true, (102243/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 53, 14, 12, 63, 57, 19], ⟨478, true, (148057/1000000)⟩⟩]
def state13 : List Endpoint := [⟨478, true, (148057/1000000)⟩, ⟨678, true, (102243/1000000)⟩, ⟨579, true, (2979/25000)⟩, ⟨469, true, (216711/1000000)⟩, ⟨389, true, (324573/1000000)⟩, ⟨138, true, (178207/500000)⟩, ⟨49, true, (346261/1000000)⟩, ⟨14, true, (318981/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [45, 10, 61, 62, 8, 26], ⟨36, true, (106149/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [45, 53, 1, 57, 67, 6], ⟨137, true, (64867/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [45, 14, 53, 54, 44, 10, 28], ⟨37, true, (15497/50000)⟩⟩, ⟨.polynomial 0, [2, 74, 65], ⟨38, true, (292149/1000000)⟩⟩, ⟨.polynomial 34, [1, 74, 64], ⟨39, true, (24797/50000)⟩⟩, ⟨.polynomial 35, [78, 75, 7], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 37, [71, 67, 9], ⟨349, true, (402711/1000000)⟩⟩, ⟨.polynomial 39, [5, 67, 58], ⟨139, true, (157867/500000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (157867/500000)⟩, ⟨349, true, (402711/1000000)⟩, ⟨59, true, (7629/25000)⟩, ⟨39, true, (24797/50000)⟩, ⟨38, true, (292149/1000000)⟩, ⟨37, true, (15497/50000)⟩, ⟨137, true, (64867/500000)⟩, ⟨36, true, (106149/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨139, true, (157867/500000)⟩, ⟨349, true, (402711/1000000)⟩, ⟨59, true, (7629/25000)⟩, ⟨39, true, (24797/50000)⟩, ⟨38, true, (292149/1000000)⟩, ⟨37, true, (15497/50000)⟩, ⟨137, true, (64867/500000)⟩, ⟨478, true, (148057/1000000)⟩, ⟨678, true, (102243/1000000)⟩, ⟨579, true, (2979/25000)⟩, ⟨389, true, (324573/1000000)⟩, ⟨49, true, (346261/1000000)⟩, ⟨14, true, (318981/1000000)⟩, ⟨149, true, (118071/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨457, true, (52957/500000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 24, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [38, 37, 8], ⟨378, true, (288243/1000000)⟩⟩, ⟨.polynomial 42, [32, 8, 28], ⟨148, true, (334057/1000000)⟩⟩, ⟨.polynomial 43, [6, 38, 5, 39, 22], ⟨36, true, (5311/50000)⟩⟩, ⟨.polynomial 44, [44, 41, 43, 9, 17], ⟨136, true, (118129/1000000)⟩⟩, ⟨.polynomial 45, [37, 17, 36, 2, 20], ⟨489, true, (137411/1000000)⟩⟩, ⟨.polynomial 7, [46, 33, 5, 39, 26], ⟨149, true, (59063/500000)⟩⟩, ⟨.polynomial 13, [55, 12, 21, 23, 54, 47, 27], ⟨47, true, (2079/15625)⟩⟩, ⟨.polynomial 15, [57, 38, 55, 48, 12, 41, 30], ⟨357, true, (101337/500000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (101337/500000)⟩, ⟨47, true, (2079/15625)⟩, ⟨149, true, (59063/500000)⟩, ⟨489, true, (137411/1000000)⟩, ⟨136, true, (118129/1000000)⟩, ⟨36, true, (5311/50000)⟩, ⟨148, true, (334057/1000000)⟩, ⟨378, true, (288243/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 17, [7, 2, 18, 39, 43, 6, 30], ⟨789, true, (10873/100000)⟩⟩, ⟨.polynomial 19, [50, 55, 21, 46, 26, 39, 34], ⟨168, true, (145407/1000000)⟩⟩, ⟨.polynomial 47, [11, 56, 21, 47, 13, 40, 35], ⟨689, true, (140109/1000000)⟩⟩, ⟨.polynomial 21, [53, 37, 45, 46, 52, 20, 32], ⟨479, true, (60279/500000)⟩⟩, ⟨.polynomial 48, [9, 58, 49], ⟨38, true, (14611/50000)⟩⟩, ⟨.polynomial 22, [6, 60, 44], ⟨14, true, (19941/62500)⟩⟩, ⟨.polynomial 23, [7, 59, 2], ⟨49, true, (173307/500000)⟩⟩, ⟨.polynomial 27, [11, 52, 5], ⟨138, true, (44567/125000)⟩⟩]
def state16 : List Endpoint := [⟨138, true, (44567/125000)⟩, ⟨49, true, (173307/500000)⟩, ⟨14, true, (19941/62500)⟩, ⟨38, true, (14611/50000)⟩, ⟨479, true, (60279/500000)⟩, ⟨689, true, (140109/1000000)⟩, ⟨168, true, (145407/1000000)⟩, ⟨789, true, (10873/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [53, 52, 5], ⟨389, true, (326109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [41, 54, 63, 14, 2, 18, 12], ⟨469, true, (219223/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [41, 49, 65, 11, 20, 50, 46], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [42, 50, 66, 12, 65, 49, 9], ⟨678, true, (5113/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 49, 26, 12, 59, 53, 18], ⟨478, true, (7437/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [41, 10, 57, 58, 8, 24], ⟨36, true, (10623/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [41, 49, 1, 53, 63, 6], ⟨137, true, (129749/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [41, 14, 49, 50, 40, 10, 26], ⟨37, true, (310021/1000000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (310021/1000000)⟩, ⟨137, true, (129749/1000000)⟩, ⟨36, true, (10623/100000)⟩, ⟨478, true, (7437/50000)⟩, ⟨678, true, (5113/50000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨469, true, (219223/1000000)⟩, ⟨389, true, (326109/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 0, [2, 70, 61], ⟨38, true, (29223/100000)⟩⟩, ⟨.polynomial 34, [1, 70, 60], ⟨39, true, (496021/1000000)⟩⟩, ⟨.polynomial 35, [74, 71, 7], ⟨59, true, (305203/1000000)⟩⟩, ⟨.polynomial 37, [67, 63, 9], ⟨349, true, (405223/1000000)⟩⟩, ⟨.polynomial 39, [5, 63, 54], ⟨139, true, (315749/1000000)⟩⟩, ⟨.polynomial 40, [67, 66, 9], ⟨378, true, (14413/50000)⟩⟩, ⟨.polynomial 42, [61, 9, 57], ⟨148, true, (16737/50000)⟩⟩, ⟨.polynomial 43, [6, 67, 5, 68, 51], ⟨36, true, (53121/500000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (53121/500000)⟩, ⟨148, true, (16737/50000)⟩, ⟨378, true, (14413/50000)⟩, ⟨139, true, (315749/1000000)⟩, ⟨349, true, (405223/1000000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨39, true, (496021/1000000)⟩, ⟨38, true, (29223/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨36, true, (53121/500000)⟩, ⟨148, true, (16737/50000)⟩, ⟨378, true, (14413/50000)⟩, ⟨139, true, (315749/1000000)⟩, ⟨349, true, (405223/1000000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨39, true, (496021/1000000)⟩, ⟨37, true, (310021/1000000)⟩, ⟨137, true, (129749/1000000)⟩, ⟨389, true, (326109/1000000)⟩, ⟨49, true, (173307/500000)⟩, ⟨14, true, (19941/62500)⟩, ⟨347, false, (1297/2000)⟩, ⟨457, true, (52957/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 9, 15, 17, 18, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [38, 35, 37, 8, 12], ⟨136, true, (29533/250000)⟩⟩, ⟨.polynomial 7, [39, 26, 4, 32, 19], ⟨149, true, (7383/62500)⟩⟩, ⟨.polynomial 13, [47, 10, 15, 16, 46, 40, 20], ⟨47, true, (133059/1000000)⟩⟩, ⟨.polynomial 15, [49, 31, 47, 41, 10, 34, 23], ⟨357, true, (202687/1000000)⟩⟩, ⟨.polynomial 17, [6, 2, 13, 32, 36, 5, 23], ⟨789, true, (13621/125000)⟩⟩, ⟨.polynomial 19, [43, 47, 16, 39, 19, 32, 27], ⟨168, true, (29083/200000)⟩⟩, ⟨.polynomial 47, [10, 48, 16, 40, 12, 33, 28], ⟨689, true, (140441/1000000)⟩⟩, ⟨.polynomial 48, [7, 49, 41], ⟨38, true, (146121/500000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (146121/500000)⟩, ⟨689, true, (140441/1000000)⟩, ⟨168, true, (29083/200000)⟩, ⟨789, true, (13621/125000)⟩, ⟨357, true, (202687/1000000)⟩, ⟨47, true, (133059/1000000)⟩, ⟨149, true, (7383/62500)⟩, ⟨136, true, (29533/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 22, [5, 51, 36], ⟨14, true, (319059/1000000)⟩⟩, ⟨.polynomial 27, [8, 43, 3], ⟨138, true, (356547/1000000)⟩⟩, ⟨.polynomial 28, [44, 43, 3], ⟨389, true, (326441/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [31, 39, 54, 8, 16, 40, 36], ⟨579, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [32, 40, 55, 9, 54, 39, 6], ⟨678, true, (51131/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [31, 39, 21, 9, 49, 43, 14], ⟨478, true, (148901/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [31, 7, 47, 48, 6, 20], ⟨36, true, (26561/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [31, 39, 1, 43, 53, 5], ⟨137, true, (519/4000)⟩⟩]
def state20 : List Endpoint := [⟨137, true, (519/4000)⟩, ⟨36, true, (26561/250000)⟩, ⟨478, true, (148901/1000000)⟩, ⟨678, true, (51131/500000)⟩, ⟨579, true, (14901/125000)⟩, ⟨389, true, (326441/1000000)⟩, ⟨138, true, (356547/1000000)⟩, ⟨14, true, (319059/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [31, 11, 39, 40, 30, 8, 22], ⟨37, true, (62007/200000)⟩⟩, ⟨.polynomial 0, [2, 59, 51], ⟨38, true, (73061/250000)⟩⟩, ⟨.polynomial 34, [1, 59, 50], ⟨39, true, (99207/200000)⟩⟩, ⟨.polynomial 35, [63, 60, 7], ⟨59, true, (38151/125000)⟩⟩, ⟨.polynomial 40, [55, 54, 7], ⟨378, true, (144131/500000)⟩⟩, ⟨.polynomial 42, [49, 7, 45], ⟨148, true, (334901/1000000)⟩⟩, ⟨.polynomial 43, [4, 55, 3, 56, 39], ⟨36, true, (53123/500000)⟩⟩, ⟨.polynomial 15, [69, 51, 67, 61, 6, 54, 43], ⟨357, true, (202689/1000000)⟩⟩]
def state21 : List Endpoint := [⟨357, true, (202689/1000000)⟩, ⟨36, true, (53123/500000)⟩, ⟨148, true, (334901/1000000)⟩, ⟨378, true, (144131/500000)⟩, ⟨59, true, (38151/125000)⟩, ⟨39, true, (99207/200000)⟩, ⟨38, true, (73061/250000)⟩, ⟨37, true, (62007/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨357, true, (202689/1000000)⟩, ⟨36, true, (53123/500000)⟩, ⟨148, true, (334901/1000000)⟩, ⟨378, true, (144131/500000)⟩, ⟨59, true, (38151/125000)⟩, ⟨39, true, (99207/200000)⟩, ⟨137, true, (519/4000)⟩, ⟨389, true, (326441/1000000)⟩, ⟨14, true, (319059/1000000)⟩, ⟨47, true, (133059/1000000)⟩, ⟨149, true, (7383/62500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 8, 13, 15, 21, 22, 38, 39, 42, 43, 44, 45, 47, 48, 49, 50, 52, 53, 54, 55, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [3, 10, 7, 21, 25, 2, 14], ⟨789, true, (109021/1000000)⟩⟩, ⟨.polynomial 48, [2, 34, 27], ⟨38, true, (146123/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [17, 23, 36, 11, 6, 24, 21], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [16, 23, 9, 3, 30, 26, 5], ⟨478, true, (148939/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [16, 3, 21, 22, 15, 2, 9], ⟨37, true, (310037/1000000)⟩⟩, ⟨.polynomial 35, [40, 37, 2], ⟨59, true, (305209/1000000)⟩⟩, ⟨.polynomial 42, [27, 2, 24], ⟨148, true, (334939/1000000)⟩⟩, ⟨.polynomial 15, [43, 28, 42, 36, 2, 31, 22], ⟨357, true, (20269/100000)⟩⟩]
def state22 : List Endpoint := [⟨357, true, (20269/100000)⟩, ⟨148, true, (334939/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨37, true, (310037/1000000)⟩, ⟨478, true, (148939/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨38, true, (146123/500000)⟩, ⟨789, true, (109021/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 28, 14, 0, 35, 31, 1], ⟨478, true, (37237/250000)⟩⟩, ⟨.polynomial 42, [30, 0, 27], ⟨148, true, (83737/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [26, 36, 43, 11, 18, 39, 0], ⟨146, true, (77367/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [24, 31, 17, 3, 38, 34, 1], ⟨478, true, (2979/20000)⟩⟩, ⟨.polynomial 42, [33, 0, 30], ⟨148, true, (6699/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [26, 33, 19, 5, 40, 36, 0], ⟨478, true, (148951/1000000)⟩⟩, ⟨.polynomial 42, [35, 0, 32], ⟨148, true, (334951/1000000)⟩⟩]
def state23 : List Endpoint := [⟨148, true, (334951/1000000)⟩, ⟨478, true, (148951/1000000)⟩, ⟨148, true, (6699/20000)⟩, ⟨478, true, (2979/20000)⟩, ⟨146, true, (77367/200000)⟩, ⟨148, true, (83737/250000)⟩, ⟨478, true, (37237/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-146123/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-305209/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-334951/1000000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-77367/200000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
namespace CoordinateRelation23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state23, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (146123/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((146123/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (334951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((334951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (77367/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((77367/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation23.terms (by simpa [CoordinateRelation23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((124073/1000000),(93649/200000)), ((61847/500000),(465521/1000000)), ((536547/1000000),(436617/500000)), ((536547/1000000),(436617/500000)), ((536547/1000000),(436617/500000)), ((536547/1000000),(875927/1000000)), ((22489/50000),(166973/200000)), ((124073/1000000),(466093/1000000)), ((18051/125000),(275267/500000)), ((438389/1000000),(97827/125000)), ((742039/1000000),1), ((139833/1000000),(269581/500000)), ((61847/500000),(6563/12500)), ((742039/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(558181/1000000)), ((267687/500000),(21853/25000)), ((535621/1000000),(220/251)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((418431/1000000),(852577/1000000)), ((61949/500000),(282819/500000)), ((31/251),(110777/200000)), ((434769/1000000),(156699/200000)), ((71447/100000),1), ((4303/31250),(67693/125000)), ((31/251),(528279/1000000)), ((713431/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(4303/31250)⟩, ⟨1,12,false,(528279/1000000)⟩, ⟨2,1,false,(558181/1000000)⟩, ⟨3,2,false,(21853/25000)⟩, ⟨3,10,true,(71447/100000)⟩, ⟨4,3,true,(535621/1000000)⟩, ⟨5,11,false,(67693/125000)⟩, ⟨6,7,true,(61949/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61949/500000),(470329/1000000)), ((31/251),(558181/1000000)), ((267687/500000),(21853/25000)), ((535621/1000000),(438051/500000)), ((267687/500000),(21853/25000)), ((535621/1000000),(438051/500000)), ((418431/1000000),(852409/1000000)), ((61949/500000),(24483/50000)), ((70057/500000),(110777/200000)), ((434769/1000000),(156699/200000)), ((71447/100000),1), ((4303/31250),(67693/125000)), ((31/251),(528279/1000000)), ((713431/1000000),1)]
def cutGroup1 : List Cut := [⟨7,6,false,(852409/1000000)⟩, ⟨8,7,false,(24483/50000)⟩, ⟨9,8,true,(70057/500000)⟩, ⟨10,5,true,(535621/1000000)⟩, ⟨11,4,false,(21853/25000)⟩, ⟨12,0,true,(61949/500000)⟩, ⟨13,3,false,(438051/500000)⟩, ⟨14,5,false,(438051/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61949/500000),(468817/1000000)), ((30909/250000),(29157/62500)), ((267687/500000),(21853/25000)), ((535621/1000000),(21853/25000)), ((535621/1000000),(21853/25000)), ((535621/1000000),(438051/500000)), ((224663/500000),(852409/1000000)), ((61949/500000),(24483/50000)), ((70057/500000),(110777/200000)), ((435331/1000000),(156699/200000)), ((71447/100000),1), ((4303/31250),(67693/125000)), ((30909/250000),(528279/1000000)), ((713431/1000000),1)]
def cutGroup2 : List Cut := [⟨15,12,true,(30909/250000)⟩, ⟨16,1,true,(30909/250000)⟩, ⟨17,3,false,(21853/25000)⟩, ⟨17,4,true,(535621/1000000)⟩, ⟨18,0,false,(468817/1000000)⟩, ⟨19,1,false,(29157/62500)⟩, ⟨20,6,true,(224663/500000)⟩, ⟨21,9,true,(435331/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((1549/12500),(468817/1000000)), ((30909/250000),(29157/62500)), ((535621/1000000),(873463/1000000)), ((536119/1000000),(21853/25000)), ((535621/1000000),(21853/25000)), ((535621/1000000),(438051/500000)), ((224663/500000),(852409/1000000)), ((61949/500000),(24483/50000)), ((70057/500000),(110777/200000)), ((435331/1000000),(156699/200000)), ((369777/500000),1), ((3479/25000),(67693/125000)), ((30909/250000),(26287/50000)), ((369777/500000),1)]
def cutGroup3 : List Cut := [⟨22,10,true,(369777/500000)⟩, ⟨22,13,true,(369777/500000)⟩, ⟨23,2,true,(535621/1000000)⟩, ⟨24,0,true,(1549/12500)⟩, ⟨0,11,true,(3479/25000)⟩, ⟨1,12,false,(26287/50000)⟩, ⟨3,2,false,(873463/1000000)⟩, ⟨4,3,true,(536119/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((1549/12500),(468817/1000000)), ((30909/250000),(29157/62500)), ((535621/1000000),(873463/1000000)), ((536119/1000000),(21853/25000)), ((535621/1000000),(21853/25000)), ((535621/1000000),(10951/12500)), ((224663/500000),(418977/500000)), ((31007/250000),(234627/500000)), ((70057/500000),(275629/500000)), ((435331/1000000),(391403/500000)), ((369777/500000),1), ((3479/25000),(269843/500000)), ((30909/250000),(26287/50000)), ((369777/500000),1)]
def cutGroup4 : List Cut := [⟨5,11,false,(269843/500000)⟩, ⟨25,5,false,(10951/12500)⟩, ⟨6,7,true,(31007/250000)⟩, ⟨7,6,false,(418977/500000)⟩, ⟨8,7,false,(97673/200000)⟩, ⟨26,9,false,(391403/500000)⟩, ⟨27,8,false,(275629/500000)⟩, ⟨28,7,false,(234627/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31007/250000),(468817/1000000)), ((123679/1000000),(29157/62500)), ((535621/1000000),(873463/1000000)), ((536119/1000000),(873463/1000000)), ((535621/1000000),(873463/1000000)), ((536119/1000000),(218993/250000)), ((224663/500000),(418977/500000)), ((31007/250000),(234627/500000)), ((70969/500000),(275629/500000)), ((435331/1000000),(391403/500000)), ((369777/500000),1), ((3479/25000),(269843/500000)), ((123679/1000000),(26287/50000)), ((369777/500000),1)]
def cutGroup5 : List Cut := [⟨9,8,true,(70969/500000)⟩, ⟨10,5,true,(536119/1000000)⟩, ⟨11,4,false,(873463/1000000)⟩, ⟨12,0,true,(31007/250000)⟩, ⟨14,5,false,(218993/250000)⟩, ⟨15,12,true,(123679/1000000)⟩, ⟨16,1,true,(123679/1000000)⟩, ⟨17,3,false,(873463/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31007/250000),(468393/1000000)), ((123679/1000000),(93159/200000)), ((536119/1000000),(873463/1000000)), ((536119/1000000),(873463/1000000)), ((536119/1000000),(873463/1000000)), ((536119/1000000),(218993/250000)), ((22483/50000),(418977/500000)), ((31007/250000),(234627/500000)), ((70969/500000),(275629/500000)), ((218739/500000),(391403/500000)), ((29653/40000),1), ((3479/25000),(269843/500000)), ((123679/1000000),(26287/50000)), ((29653/40000),1)]
def cutGroup6 : List Cut := [⟨17,4,true,(536119/1000000)⟩, ⟨18,0,false,(468393/1000000)⟩, ⟨19,1,false,(93159/200000)⟩, ⟨20,6,true,(22483/50000)⟩, ⟨21,9,true,(218739/500000)⟩, ⟨22,10,true,(29653/40000)⟩, ⟨22,13,true,(29653/40000)⟩, ⟨23,2,true,(536119/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31007/250000),(468393/1000000)), ((123679/1000000),(93159/200000)), ((536119/1000000),(436617/500000)), ((536547/1000000),(873463/1000000)), ((536119/1000000),(873463/1000000)), ((536119/1000000),(218993/250000)), ((22483/50000),(166973/200000)), ((124073/1000000),(234627/500000)), ((70969/500000),(275629/500000)), ((218739/500000),(97827/125000)), ((29653/40000),1), ((139833/1000000),(269581/500000)), ((123679/1000000),(6563/12500)), ((29653/40000),1)]
def cutGroup7 : List Cut := [⟨0,11,true,(139833/1000000)⟩, ⟨1,12,false,(6563/12500)⟩, ⟨3,2,false,(436617/500000)⟩, ⟨4,3,true,(536547/1000000)⟩, ⟨5,11,false,(269581/500000)⟩, ⟨6,7,true,(124073/1000000)⟩, ⟨7,6,false,(166973/200000)⟩, ⟨26,9,false,(97827/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124073/1000000),(468393/1000000)), ((123679/1000000),(93159/200000)), ((536119/1000000),(436617/500000)), ((536547/1000000),(873463/1000000)), ((536119/1000000),(436617/500000)), ((536547/1000000),(875927/1000000)), ((22483/50000),(166973/200000)), ((124073/1000000),(466093/1000000)), ((18051/125000),(275267/500000)), ((218739/500000),(97827/125000)), ((29653/40000),1), ((139833/1000000),(269581/500000)), ((61847/500000),(6563/12500)), ((29653/40000),1)]
def cutGroup8 : List Cut := [⟨27,8,false,(275267/500000)⟩, ⟨28,7,false,(466093/1000000)⟩, ⟨9,8,true,(18051/125000)⟩, ⟨10,5,true,(536547/1000000)⟩, ⟨11,4,false,(436617/500000)⟩, ⟨12,0,true,(124073/1000000)⟩, ⟨14,5,false,(875927/1000000)⟩, ⟨15,12,true,(61847/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124073/1000000),(93649/200000)), ((61847/500000),(465521/1000000)), ((536119/1000000),(436617/500000)), ((536547/1000000),(436617/500000)), ((536547/1000000),(436617/500000)), ((536547/1000000),(875927/1000000)), ((22489/50000),(166973/200000)), ((124073/1000000),(466093/1000000)), ((18051/125000),(275267/500000)), ((438389/1000000),(97827/125000)), ((742039/1000000),1), ((139833/1000000),(269581/500000)), ((61847/500000),(6563/12500)), ((29653/40000),1)]
def cutGroup9 : List Cut := [⟨16,1,true,(61847/500000)⟩, ⟨17,3,false,(436617/500000)⟩, ⟨17,4,true,(536547/1000000)⟩, ⟨18,0,false,(93649/200000)⟩, ⟨19,1,false,(465521/1000000)⟩, ⟨20,6,true,(22489/50000)⟩, ⟨21,9,true,(438389/1000000)⟩, ⟨22,10,true,(742039/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨22,13,true,(742039/1000000)⟩, ⟨23,2,true,(536547/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state23, e.Holds (areaVars W)) :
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
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  exact coordinate_bounds p hbox hs hstate23


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,9) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((22483864037/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5193381207/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2459364167/25000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((34449109839/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-5715855237/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-21985310063/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((38596130541/500000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((43482389267/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-65503581/1600000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((13987/1000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3369837663/50000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-32639517099/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩]) ht12 (by rfl)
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
  exact ht21

def seeds : List Endpoint := [⟨189, false, (4198398241/6250000000)⟩, ⟨158, false, (202469288269/250000000000)⟩, ⟨148, false, (734095688973/1000000000000)⟩, ⟨389, false, (343023824593/500000000000)⟩, ⟨139, false, (343205776941/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (436617/500000)⟩, ⟨349, false, (411985138301/500000000000)⟩, ⟨134, false, (874482078929/1000000000000)⟩, ⟨124, false, (437796946029/500000000000)⟩, ⟨89, false, (5462359891/6250000000)⟩, ⟨15, false, (164136118959/250000000000)⟩, ⟨14, false, (375927/500000)⟩, ⟨39, false, (415016262919/500000000000)⟩, ⟨38, false, (265086067789/500000000000)⟩, ⟨34, false, (410947582213/500000000000)⟩, ⟨25, false, (131286114737/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125517921071/1000000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨349, true, (35110970249/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (63383/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (89052417787/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (536547/1000000)⟩, ⟨34, true, (172692343639/500000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (4198398241/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((4198398241/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (202469288269/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((202469288269/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (734095688973/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((734095688973/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (343023824593/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((343023824593/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (343205776941/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((343205776941/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (436617/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((436617/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (411985138301/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((411985138301/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (874482078929/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((874482078929/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (437796946029/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((437796946029/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (5462359891/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((5462359891/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (164136118959/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((164136118959/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (375927/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((375927/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (415016262919/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((415016262919/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (265086067789/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((265086067789/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (410947582213/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((410947582213/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (131286114737/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((131286114737/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (125517921071/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-125517921071/1000000000000))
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
    floor_seed hs (3,4,9) true (35110970249/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-35110970249/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (63383/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-63383/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (89052417787/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-89052417787/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (536547/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-536547/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (172692343639/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-172692343639/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(1,[36, 689]), (-1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(-1,[346, 89]), (1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(1,[134, 478]), (-1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 51, 37], ⟨36, false, (344173/1000000)⟩⟩, ⟨.polynomial 1, [67, 57, 66, 63, 17], ⟨13, true, (57771/500000)⟩⟩, ⟨.polynomial 2, [68, 46, 0, 49, 17], ⟨123, true, (471/4000)⟩⟩, ⟨.polynomial 3, [65, 45, 63, 48, 18], ⟨358, true, (103743/1000000)⟩⟩, ⟨.polynomial 4, [48, 40, 47, 43, 11], ⟨136, true, (5491/50000)⟩⟩, ⟨.polynomial 5, [68, 32, 63, 47, 13], ⟨48, true, (17483/125000)⟩⟩, ⟨.polynomial 6, [50, 30, 45, 38, 12], ⟨149, true, (57007/500000)⟩⟩, ⟨.polynomial 7, [51, 26, 47, 35, 9], ⟨137, true, (24653/200000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (24653/200000)⟩, ⟨149, true, (57007/500000)⟩, ⟨48, true, (17483/125000)⟩, ⟨136, true, (5491/50000)⟩, ⟨358, true, (103743/1000000)⟩, ⟨123, true, (471/4000)⟩, ⟨13, true, (57771/500000)⟩, ⟨36, false, (344173/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 44, 58, 45, 7], ⟨689, true, (100519/1000000)⟩⟩, ⟨.polynomial 9, [53, 60, 36, 70, 51, 62, 14], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 10, [57, 62, 54, 74, 7, 67, 19], ⟨37, true, (28963/250000)⟩⟩, ⟨.polynomial 11, [54, 59, 47, 5, 52, 62, 25], ⟨469, true, (61373/500000)⟩⟩, ⟨.polynomial 12, [71, 4, 43, 10, 67, 56, 18], ⟨47, true, (111357/1000000)⟩⟩, ⟨.polynomial 13, [41, 46, 32, 54, 40, 47, 17], ⟨478, true, (56829/500000)⟩⟩, ⟨.polynomial 14, [76, 42, 69, 58, 3, 46, 26], ⟨357, true, (5361/31250)⟩⟩, ⟨.polynomial 15, [0, 42, 50, 47, 11, 43, 23], ⟨578, true, (105811/1000000)⟩⟩]
def state1 : List Endpoint := [⟨578, true, (105811/1000000)⟩, ⟨357, true, (5361/31250)⟩, ⟨478, true, (56829/500000)⟩, ⟨47, true, (111357/1000000)⟩, ⟨469, true, (61373/500000)⟩, ⟨37, true, (28963/250000)⟩, ⟨46, true, (71839/500000)⟩, ⟨689, true, (100519/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [51, 9, 49, 44, 50, 43, 24], ⟨789, true, (47859/500000)⟩⟩, ⟨.polynomial 17, [79, 37, 73, 55, 15, 40, 23], ⟨67, true, (99161/1000000)⟩⟩, ⟨.polynomial 18, [63, 69, 77, 55, 80, 44, 33], ⟨568, true, (95209/1000000)⟩⟩, ⟨.polynomial 19, [63, 70, 77, 56, 17, 45, 34], ⟨168, true, (123171/1000000)⟩⟩, ⟨.polynomial 20, [82, 39, 76, 55, 18, 4, 26], ⟨78, true, (40071/250000)⟩⟩, ⟨.polynomial 21, [66, 39, 53, 55, 65, 43, 27], ⟨479, true, (100779/1000000)⟩⟩, ⟨.polynomial 22, [9, 74, 50], ⟨14, true, (297357/1000000)⟩⟩, ⟨.polynomial 23, [10, 72, 1], ⟨49, true, (19071/62500)⟩⟩]
def state2 : List Endpoint := [⟨49, true, (19071/62500)⟩, ⟨14, true, (297357/1000000)⟩, ⟨479, true, (100779/1000000)⟩, ⟨78, true, (40071/250000)⟩, ⟨168, true, (123171/1000000)⟩, ⟨568, true, (95209/1000000)⟩, ⟨67, true, (99161/1000000)⟩, ⟨789, true, (47859/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [3, 73, 7], ⟨89, true, (174501/500000)⟩⟩, ⟨.polynomial 25, [33, 17, 53], ⟨347, false, (329109/500000)⟩⟩, ⟨.polynomial 26, [69, 62, 14], ⟨349, true, (154373/500000)⟩⟩, ⟨.polynomial 27, [22, 64, 7], ⟨138, true, (325991/1000000)⟩⟩, ⟨.polynomial 28, [65, 64, 19], ⟨389, true, (286519/1000000)⟩⟩, ⟨.polynomial 29, [57, 15, 48], ⟨148, true, (149829/500000)⟩⟩, ⟨.polynomial 30, [55, 14, 49], ⟨158, true, (291811/1000000)⟩⟩, ⟨.polynomial 31, [1, 31], ⟨489, true, (10289/100000)⟩⟩]
def state3 : List Endpoint := [⟨489, true, (10289/100000)⟩, ⟨158, true, (291811/1000000)⟩, ⟨148, true, (149829/500000)⟩, ⟨389, true, (286519/1000000)⟩, ⟨138, true, (325991/1000000)⟩, ⟨349, true, (154373/500000)⟩, ⟨347, false, (329109/500000)⟩, ⟨89, true, (174501/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨489, true, (10289/100000)⟩, ⟨158, true, (291811/1000000)⟩, ⟨148, true, (149829/500000)⟩, ⟨389, true, (286519/1000000)⟩, ⟨138, true, (325991/1000000)⟩, ⟨349, true, (154373/500000)⟩, ⟨347, false, (329109/500000)⟩, ⟨89, true, (174501/500000)⟩, ⟨49, true, (19071/62500)⟩, ⟨14, true, (297357/1000000)⟩, ⟨168, true, (123171/1000000)⟩, ⟨568, true, (95209/1000000)⟩, ⟨67, true, (99161/1000000)⟩, ⟨357, true, (5361/31250)⟩, ⟨47, true, (111357/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨137, true, (24653/200000)⟩, ⟨149, true, (57007/500000)⟩, ⟨358, true, (103743/1000000)⟩, ⟨189, false, (4198398241/6250000000)⟩, ⟨158, false, (202469288269/250000000000)⟩, ⟨148, false, (734095688973/1000000000000)⟩, ⟨389, false, (343023824593/500000000000)⟩, ⟨139, false, (343205776941/500000000000)⟩, ⟨135, false, (436617/500000)⟩, ⟨134, false, (874482078929/1000000000000)⟩, ⟨89, false, (5462359891/6250000000)⟩, ⟨15, false, (164136118959/250000000000)⟩, ⟨14, false, (375927/500000)⟩, ⟨39, false, (415016262919/500000000000)⟩, ⟨38, false, (265086067789/500000000000)⟩, ⟨34, false, (410947582213/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125517921071/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (63383/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (89052417787/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (536547/1000000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 17, 19, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 56, 57, 58, 60, 61, 62, 64, 66, 68, 69, 70, 74, 75, 76, 77, 78, 81, 83, 84, 86, 87, 88, 91, 92, 93, 94] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [57], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 33, [50], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [32, 47, 55, 62, 31, 28], ⟨69, false, (712961/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [33, 48, 56, 63, 61, 53, 44], ⟨456, true, (113851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [34, 49, 57, 64, 13, 53, 6], ⟨146, true, (367337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [35, 50, 58, 65, 13, 10, 5], ⟨469, true, (174477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [36, 51, 59, 66, 13, 9], ⟨689, true, (111479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [35, 46, 61, 21, 62, 47, 43], ⟨579, true, (116007/1000000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (116007/1000000)⟩, ⟨689, true, (111479/1000000)⟩, ⟨469, true, (174477/1000000)⟩, ⟨146, true, (367337/1000000)⟩, ⟨456, true, (113851/1000000)⟩, ⟨69, false, (712961/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [35, 45, 62, 64, 23, 4, 3], ⟨467, true, (76991/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [36, 46, 63, 65, 62, 20, 19], ⟨678, true, (48793/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 42, 62, 22, 68, 6, 50], ⟨457, true, (106821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 2, 57, 59, 60, 27], ⟨136, true, (115471/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 49, 28, 25, 59, 53, 14], ⟨478, true, (133599/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [36, 46, 56, 29, 31, 14, 48], ⟨578, true, (121391/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [35, 48, 1, 53, 39, 61], ⟨347, false, (641131/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [36, 49, 2, 54, 64, 19], ⟨137, true, (129219/1000000)⟩⟩]
def state5 : List Endpoint := [⟨137, true, (129219/1000000)⟩, ⟨347, false, (641131/1000000)⟩, ⟨578, true, (121391/1000000)⟩, ⟨478, true, (133599/1000000)⟩, ⟨136, true, (115471/1000000)⟩, ⟨457, true, (106821/1000000)⟩, ⟨678, true, (48793/500000)⟩, ⟨467, true, (76991/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [36, 50, 2, 53, 77, 15, 75], ⟨37, true, (154287/500000)⟩⟩, ⟨.polynomial 34, [0, 69, 60], ⟨39, true, (247287/500000)⟩⟩, ⟨.polynomial 35, [74, 70, 10], ⟨59, true, (302007/1000000)⟩⟩, ⟨.polynomial 36, [67, 65, 10], ⟨347, true, (169991/500000)⟩⟩, ⟨.polynomial 37, [68, 64, 14], ⟨349, true, (360477/1000000)⟩⟩, ⟨.polynomial 38, [9, 66, 31], ⟨138, true, (165821/500000)⟩⟩, ⟨.polynomial 39, [6, 65, 55], ⟨139, true, (315219/1000000)⟩⟩, ⟨.polynomial 40, [69, 68, 13], ⟨378, true, (141793/500000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (141793/500000)⟩, ⟨139, true, (315219/1000000)⟩, ⟨138, true, (165821/500000)⟩, ⟨349, true, (360477/1000000)⟩, ⟨347, true, (169991/500000)⟩, ⟨59, true, (302007/1000000)⟩, ⟨39, true, (247287/500000)⟩, ⟨37, true, (154287/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨378, true, (141793/500000)⟩, ⟨139, true, (315219/1000000)⟩, ⟨138, true, (165821/500000)⟩, ⟨349, true, (360477/1000000)⟩, ⟨347, true, (169991/500000)⟩, ⟨59, true, (302007/1000000)⟩, ⟨39, true, (247287/500000)⟩, ⟨37, true, (154287/500000)⟩, ⟨137, true, (129219/1000000)⟩, ⟨347, false, (641131/1000000)⟩, ⟨478, true, (133599/1000000)⟩, ⟨457, true, (106821/1000000)⟩, ⟨579, true, (116007/1000000)⟩, ⟨689, true, (111479/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨14, true, (297357/1000000)⟩, ⟨149, true, (57007/500000)⟩, ⟨189, false, (4198398241/6250000000)⟩, ⟨148, false, (734095688973/1000000000000)⟩, ⟨389, false, (343023824593/500000000000)⟩, ⟨135, false, (436617/500000)⟩, ⟨134, false, (874482078929/1000000000000)⟩, ⟨14, false, (375927/500000)⟩, ⟨38, false, (265086067789/500000000000)⟩, ⟨34, false, (410947582213/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125517921071/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (63383/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (89052417787/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (536547/1000000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 16, 17, 22, 23, 33, 41, 43, 45, 46, 48, 49, 52, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 41, [37, 36, 13], ⟨389, true, (297479/1000000)⟩⟩, ⟨.polynomial 42, [32, 11, 28], ⟨148, true, (319599/1000000)⟩⟩, ⟨.polynomial 43, [51, 38, 8, 39, 22], ⟨36, true, (3277/31250)⟩⟩, ⟨.polynomial 44, [44, 41, 43, 11, 12], ⟨136, true, (29853/250000)⟩⟩, ⟨.polynomial 45, [8, 2, 43, 35, 26], ⟨478, true, (2096/15625)⟩⟩, ⟨.polynomial 46, [38, 22, 37, 3, 19], ⟨489, true, (16473/125000)⟩⟩, ⟨.polynomial 6, [47, 34, 7, 40, 27], ⟨149, true, (5961/50000)⟩⟩, ⟨.polynomial 7, [48, 34, 9, 38, 26], ⟨137, true, (64967/500000)⟩⟩]
def state7 : List Endpoint := [⟨137, true, (64967/500000)⟩, ⟨149, true, (5961/50000)⟩, ⟨489, true, (16473/125000)⟩, ⟨478, true, (2096/15625)⟩, ⟨136, true, (29853/250000)⟩, ⟨36, true, (3277/31250)⟩, ⟨148, true, (319599/1000000)⟩, ⟨389, true, (297479/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 12, [56, 0, 19, 23, 55, 49, 29], ⟨47, true, (67271/500000)⟩⟩, ⟨.polynomial 47, [57, 10, 41, 24, 14, 50, 30], ⟨49, true, (41753/125000)⟩⟩, ⟨.polynomial 14, [60, 41, 57, 51, 17, 44, 33], ⟨357, true, (101863/500000)⟩⟩, ⟨.polynomial 16, [11, 4, 10, 42, 46, 9, 33], ⟨789, true, (104287/1000000)⟩⟩, ⟨.polynomial 19, [53, 57, 28, 49, 27, 42, 37], ⟨168, true, (2246/15625)⟩⟩, ⟨.polynomial 48, [16, 58, 3, 50, 19, 43, 38], ⟨689, true, (134547/1000000)⟩⟩, ⟨.polynomial 21, [56, 40, 48, 49, 55, 26, 35], ⟨479, true, (14883/125000)⟩⟩, ⟨.polynomial 49, [12, 60, 52], ⟨38, true, (18179/62500)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (18179/62500)⟩, ⟨479, true, (14883/125000)⟩, ⟨689, true, (134547/1000000)⟩, ⟨168, true, (2246/15625)⟩, ⟨789, true, (104287/1000000)⟩, ⟨357, true, (101863/500000)⟩, ⟨49, true, (41753/125000)⟩, ⟨47, true, (67271/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [7, 62, 47], ⟨14, true, (160271/500000)⟩⟩, ⟨.polynomial 23, [8, 61, 2], ⟨49, true, (173303/500000)⟩⟩, ⟨.polynomial 27, [14, 55, 5], ⟨138, true, (89039/250000)⟩⟩, ⟨.polynomial 28, [56, 55, 5], ⟨389, true, (320547/1000000)⟩⟩, ⟨.polynomial 29, [51, 15, 47], ⟨148, true, (20009/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [45, 58, 66, 18, 12, 25, 16], ⟨467, true, (2129/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [46, 59, 67, 19, 4, 25, 16], ⟨469, true, (209583/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [46, 54, 69, 14, 28, 55, 51], ⟨579, true, (29713/250000)⟩⟩]
def state9 : List Endpoint := [⟨579, true, (29713/250000)⟩, ⟨469, true, (209583/1000000)⟩, ⟨467, true, (2129/12500)⟩, ⟨148, true, (20009/62500)⟩, ⟨389, true, (320547/1000000)⟩, ⟨138, true, (89039/250000)⟩, ⟨49, true, (173303/500000)⟩, ⟨14, true, (160271/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [47, 55, 70, 15, 69, 54, 11], ⟨678, true, (319/3125)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [34, 3, 63, 65, 66, 17], ⟨136, true, (29879/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 55, 18, 15, 65, 59, 5], ⟨478, true, (18249/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [47, 13, 63, 64, 11, 33], ⟨36, true, (106473/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [47, 55, 1, 59, 69, 9], ⟨137, true, (1663/12500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [47, 17, 55, 56, 44, 13, 35], ⟨37, true, (310487/1000000)⟩⟩, ⟨.polynomial 0, [2, 75, 67], ⟨38, true, (292473/1000000)⟩⟩, ⟨.polynomial 34, [1, 75, 66], ⟨39, true, (496487/1000000)⟩⟩]
def state10 : List Endpoint := [⟨39, true, (496487/1000000)⟩, ⟨38, true, (292473/1000000)⟩, ⟨37, true, (310487/1000000)⟩, ⟨137, true, (1663/12500)⟩, ⟨36, true, (106473/1000000)⟩, ⟨478, true, (18249/125000)⟩, ⟨136, true, (29879/250000)⟩, ⟨678, true, (319/3125)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨39, true, (496487/1000000)⟩, ⟨38, true, (292473/1000000)⟩, ⟨37, true, (310487/1000000)⟩, ⟨137, true, (1663/12500)⟩, ⟨478, true, (18249/125000)⟩, ⟨136, true, (29879/250000)⟩, ⟨678, true, (319/3125)⟩, ⟨579, true, (29713/250000)⟩, ⟨469, true, (209583/1000000)⟩, ⟨467, true, (2129/12500)⟩, ⟨389, true, (320547/1000000)⟩, ⟨49, true, (173303/500000)⟩, ⟨14, true, (160271/500000)⟩, ⟨168, true, (2246/15625)⟩, ⟨149, true, (5961/50000)⟩, ⟨347, false, (641131/1000000)⟩, ⟨457, true, (106821/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (4198398241/6250000000)⟩, ⟨148, false, (734095688973/1000000000000)⟩, ⟨389, false, (343023824593/500000000000)⟩, ⟨135, false, (436617/500000)⟩, ⟨134, false, (874482078929/1000000000000)⟩, ⟨14, false, (375927/500000)⟩, ⟨38, false, (265086067789/500000000000)⟩, ⟨34, false, (410947582213/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125517921071/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (63383/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (89052417787/500000000000)⟩, ⟨35, true, (536547/1000000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 14, 15, 19, 25, 41, 43, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 35, [48, 45, 7], ⟨59, true, (76213/250000)⟩⟩, ⟨.polynomial 36, [42, 40, 10], ⟨347, true, (2227/6250)⟩⟩, ⟨.polynomial 37, [43, 39, 10], ⟨349, true, (395583/1000000)⟩⟩, ⟨.polynomial 38, [8, 41, 16], ⟨138, true, (17813/50000)⟩⟩, ⟨.polynomial 39, [7, 40, 31], ⟨139, true, (997/3125)⟩⟩, ⟨.polynomial 40, [44, 43, 11], ⟨378, true, (3601/12500)⟩⟩, ⟨.polynomial 42, [38, 10, 34], ⟨148, true, (41499/125000)⟩⟩, ⟨.polynomial 43, [8, 44, 7, 45, 28], ⟨36, true, (2139/20000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (2139/20000)⟩, ⟨148, true, (41499/125000)⟩, ⟨378, true, (3601/12500)⟩, ⟨139, true, (997/3125)⟩, ⟨138, true, (17813/50000)⟩, ⟨349, true, (395583/1000000)⟩, ⟨347, true, (2227/6250)⟩, ⟨59, true, (76213/250000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 44, [50, 47, 49, 11, 23], ⟨136, true, (119967/1000000)⟩⟩, ⟨.polynomial 46, [43, 23, 42, 2, 26], ⟨489, true, (137133/1000000)⟩⟩, ⟨.polynomial 6, [52, 39, 5, 45, 32], ⟨149, true, (11977/100000)⟩⟩, ⟨.polynomial 7, [53, 39, 7, 43, 31], ⟨137, true, (133053/1000000)⟩⟩, ⟨.polynomial 12, [61, 0, 28, 30, 60, 54, 34], ⟨47, true, (67589/500000)⟩⟩, ⟨.polynomial 14, [63, 45, 61, 55, 15, 48, 37], ⟨357, true, (40809/200000)⟩⟩, ⟨.polynomial 16, [8, 3, 24, 46, 50, 7, 37], ⟨789, true, (27213/250000)⟩⟩, ⟨.polynomial 19, [57, 61, 27, 53, 33, 46, 41], ⟨168, true, (2287/15625)⟩⟩]
def state12 : List Endpoint := [⟨168, true, (2287/15625)⟩, ⟨789, true, (27213/250000)⟩, ⟨357, true, (40809/200000)⟩, ⟨47, true, (67589/500000)⟩, ⟨137, true, (133053/1000000)⟩, ⟨149, true, (11977/100000)⟩, ⟨489, true, (137133/1000000)⟩, ⟨136, true, (119967/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 48, [13, 62, 27, 54, 16, 47, 42], ⟨689, true, (438/3125)⟩⟩, ⟨.polynomial 21, [60, 44, 52, 53, 59, 24, 39], ⟨479, true, (4853/40000)⟩⟩, ⟨.polynomial 49, [10, 64, 56], ⟨38, true, (5859/20000)⟩⟩, ⟨.polynomial 22, [6, 66, 51], ⟨14, true, (160589/500000)⟩⟩, ⟨.polynomial 23, [7, 65, 2], ⟨49, true, (349503/1000000)⟩⟩, ⟨.polynomial 27, [12, 59, 5], ⟨138, true, (71867/200000)⟩⟩, ⟨.polynomial 28, [60, 59, 5], ⟨389, true, (4077/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [48, 61, 69, 15, 10, 21, 27], ⟨467, true, (176151/1000000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (176151/1000000)⟩, ⟨389, true, (4077/12500)⟩, ⟨138, true, (71867/200000)⟩, ⟨49, true, (349503/1000000)⟩, ⟨14, true, (160589/500000)⟩, ⟨38, true, (5859/20000)⟩, ⟨479, true, (4853/40000)⟩, ⟨689, true, (438/3125)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [49, 62, 70, 16, 3, 21, 14], ⟨469, true, (219721/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [49, 57, 72, 12, 24, 58, 54], ⟨579, true, (29801/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [50, 58, 73, 13, 72, 57, 10], ⟨678, true, (20519/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 57, 15, 13, 67, 61, 20], ⟨478, true, (37211/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [49, 11, 65, 66, 9, 28], ⟨36, true, (21403/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [49, 57, 1, 61, 71, 7], ⟨137, true, (133443/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [49, 15, 57, 58, 48, 11, 30], ⟨37, true, (311041/1000000)⟩⟩, ⟨.polynomial 0, [2, 77, 69], ⟨38, true, (58603/200000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (58603/200000)⟩, ⟨37, true, (311041/1000000)⟩, ⟨137, true, (133443/1000000)⟩, ⟨36, true, (21403/200000)⟩, ⟨478, true, (37211/250000)⟩, ⟨678, true, (20519/200000)⟩, ⟨579, true, (29801/250000)⟩, ⟨469, true, (219721/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨38, true, (58603/200000)⟩, ⟨37, true, (311041/1000000)⟩, ⟨137, true, (133443/1000000)⟩, ⟨478, true, (37211/250000)⟩, ⟨678, true, (20519/200000)⟩, ⟨579, true, (29801/250000)⟩, ⟨469, true, (219721/1000000)⟩, ⟨467, true, (176151/1000000)⟩, ⟨389, true, (4077/12500)⟩, ⟨49, true, (349503/1000000)⟩, ⟨14, true, (160589/500000)⟩, ⟨149, true, (11977/100000)⟩, ⟨347, false, (641131/1000000)⟩, ⟨457, true, (106821/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (4198398241/6250000000)⟩, ⟨148, false, (734095688973/1000000000000)⟩, ⟨389, false, (343023824593/500000000000)⟩, ⟨135, false, (436617/500000)⟩, ⟨134, false, (874482078929/1000000000000)⟩, ⟨14, false, (375927/500000)⟩, ⟨38, false, (265086067789/500000000000)⟩, ⟨34, false, (410947582213/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125517921071/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (63383/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (89052417787/500000000000)⟩, ⟨35, true, (536547/1000000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 21, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [1, 42, 33], ⟨39, true, (497041/1000000)⟩⟩, ⟨.polynomial 35, [46, 43, 6], ⟨59, true, (76301/250000)⟩⟩, ⟨.polynomial 36, [40, 38, 9], ⟨347, true, (362151/1000000)⟩⟩, ⟨.polynomial 37, [41, 37, 9], ⟨349, true, (405721/1000000)⟩⟩, ⟨.polynomial 39, [6, 37, 28], ⟨139, true, (319443/1000000)⟩⟩, ⟨.polynomial 40, [41, 40, 9], ⟨378, true, (57719/200000)⟩⟩, ⟨.polynomial 42, [35, 9, 31], ⟨148, true, (83711/250000)⟩⟩, ⟨.polynomial 43, [7, 41, 6, 42, 25], ⟨36, true, (107099/1000000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (107099/1000000)⟩, ⟨148, true, (83711/250000)⟩, ⟨378, true, (57719/200000)⟩, ⟨139, true, (319443/1000000)⟩, ⟨349, true, (405721/1000000)⟩, ⟨347, true, (362151/1000000)⟩, ⟨59, true, (76301/250000)⟩, ⟨39, true, (497041/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [47, 44, 46, 10, 20], ⟨136, true, (4801/40000)⟩⟩, ⟨.polynomial 46, [40, 20, 39, 2, 23], ⟨489, true, (138167/1000000)⟩⟩, ⟨.polynomial 6, [49, 36, 5, 42, 29], ⟨149, true, (119827/1000000)⟩⟩, ⟨.polynomial 12, [57, 13, 24, 26, 56, 50, 30], ⟨47, true, (67629/500000)⟩⟩, ⟨.polynomial 14, [59, 41, 57, 51, 13, 44, 33], ⟨357, true, (102069/500000)⟩⟩, ⟨.polynomial 16, [7, 2, 21, 42, 46, 6, 33], ⟨789, true, (109841/1000000)⟩⟩, ⟨.polynomial 19, [53, 57, 24, 49, 29, 42, 37], ⟨168, true, (3661/25000)⟩⟩, ⟨.polynomial 48, [11, 58, 24, 50, 14, 43, 38], ⟨689, true, (141697/1000000)⟩⟩]
def state16 : List Endpoint := [⟨689, true, (141697/1000000)⟩, ⟨168, true, (3661/25000)⟩, ⟨789, true, (109841/1000000)⟩, ⟨357, true, (102069/500000)⟩, ⟨47, true, (67629/500000)⟩, ⟨149, true, (119827/1000000)⟩, ⟨489, true, (138167/1000000)⟩, ⟨136, true, (4801/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 21, [56, 40, 48, 49, 55, 21, 35], ⟨479, true, (24321/200000)⟩⟩, ⟨.polynomial 49, [9, 60, 52], ⟨38, true, (293099/1000000)⟩⟩, ⟨.polynomial 22, [6, 62, 47], ⟨14, true, (160629/500000)⟩⟩, ⟨.polynomial 23, [7, 61, 2], ⟨49, true, (349863/1000000)⟩⟩, ⟨.polynomial 27, [11, 55, 5], ⟨138, true, (71893/200000)⟩⟩, ⟨.polynomial 28, [56, 55, 5], ⟨389, true, (327697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [44, 57, 65, 14, 10, 19, 25], ⟨467, true, (88901/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [45, 58, 66, 15, 3, 19, 13], ⟨469, true, (111117/500000)⟩⟩]
def state17 : List Endpoint := [⟨469, true, (111117/500000)⟩, ⟨467, true, (88901/500000)⟩, ⟨389, true, (327697/1000000)⟩, ⟨138, true, (71893/200000)⟩, ⟨49, true, (349863/1000000)⟩, ⟨14, true, (160629/500000)⟩, ⟨38, true, (293099/1000000)⟩, ⟨479, true, (24321/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 53, 68, 12, 22, 54, 50], ⟨579, true, (7453/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [46, 54, 69, 13, 68, 53, 10], ⟨678, true, (102613/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 53, 28, 13, 63, 57, 19], ⟨478, true, (4673/31250)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [45, 11, 61, 62, 9, 26], ⟨36, true, (10711/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [45, 53, 1, 57, 67, 7], ⟨137, true, (133459/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [45, 15, 53, 54, 44, 11, 28], ⟨37, true, (155569/500000)⟩⟩, ⟨.polynomial 0, [2, 73, 65], ⟨38, true, (29311/100000)⟩⟩, ⟨.polynomial 34, [1, 73, 64], ⟨39, true, (248569/500000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (248569/500000)⟩, ⟨38, true, (29311/100000)⟩, ⟨37, true, (155569/500000)⟩, ⟨137, true, (133459/1000000)⟩, ⟨36, true, (10711/100000)⟩, ⟨478, true, (4673/31250)⟩, ⟨678, true, (102613/1000000)⟩, ⟨579, true, (7453/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 35, [77, 74, 7], ⟨59, true, (9539/31250)⟩⟩, ⟨.polynomial 36, [71, 69, 10], ⟨347, true, (181901/500000)⟩⟩, ⟨.polynomial 37, [72, 68, 10], ⟨349, true, (204117/500000)⟩⟩, ⟨.polynomial 39, [6, 68, 59], ⟨139, true, (319459/1000000)⟩⟩, ⟨.polynomial 40, [72, 71, 10], ⟨378, true, (288613/1000000)⟩⟩, ⟨.polynomial 42, [66, 10, 62], ⟨148, true, (20971/62500)⟩⟩, ⟨.polynomial 43, [7, 72, 6, 73, 56], ⟨36, true, (857/8000)⟩⟩, ⟨.polynomial 44, [78, 75, 77, 10, 51], ⟨136, true, (30007/250000)⟩⟩]
def state19 : List Endpoint := [⟨136, true, (30007/250000)⟩, ⟨36, true, (857/8000)⟩, ⟨148, true, (20971/62500)⟩, ⟨378, true, (288613/1000000)⟩, ⟨139, true, (319459/1000000)⟩, ⟨349, true, (204117/500000)⟩, ⟨347, true, (181901/500000)⟩, ⟨59, true, (9539/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨136, true, (30007/250000)⟩, ⟨36, true, (857/8000)⟩, ⟨148, true, (20971/62500)⟩, ⟨378, true, (288613/1000000)⟩, ⟨139, true, (319459/1000000)⟩, ⟨349, true, (204117/500000)⟩, ⟨347, true, (181901/500000)⟩, ⟨59, true, (9539/31250)⟩, ⟨39, true, (248569/500000)⟩, ⟨37, true, (155569/500000)⟩, ⟨137, true, (133459/1000000)⟩, ⟨478, true, (4673/31250)⟩, ⟨579, true, (7453/62500)⟩, ⟨389, true, (327697/1000000)⟩, ⟨49, true, (349863/1000000)⟩, ⟨14, true, (160629/500000)⟩, ⟨149, true, (119827/1000000)⟩, ⟨457, true, (106821/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (4198398241/6250000000)⟩, ⟨148, false, (734095688973/1000000000000)⟩, ⟨389, false, (343023824593/500000000000)⟩, ⟨135, false, (436617/500000)⟩, ⟨134, false, (874482078929/1000000000000)⟩, ⟨14, false, (375927/500000)⟩, ⟨38, false, (265086067789/500000000000)⟩, ⟨34, false, (410947582213/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125517921071/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (63383/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (89052417787/500000000000)⟩, ⟨35, true, (536547/1000000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 18, 20, 21, 29, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [35, 16, 34, 2, 18], ⟨489, true, (69197/500000)⟩⟩, ⟨.polynomial 6, [44, 31, 5, 37, 24], ⟨149, true, (11983/100000)⟩⟩, ⟨.polynomial 12, [52, 12, 19, 21, 51, 45, 25], ⟨47, true, (135261/1000000)⟩⟩, ⟨.polynomial 14, [54, 36, 52, 46, 12, 39, 28], ⟨357, true, (102077/500000)⟩⟩, ⟨.polynomial 16, [7, 2, 17, 37, 41, 6, 28], ⟨789, true, (55041/500000)⟩⟩, ⟨.polynomial 19, [48, 52, 20, 44, 24, 37, 32], ⟨168, true, (146449/1000000)⟩⟩, ⟨.polynomial 48, [11, 53, 20, 45, 14, 38, 33], ⟨689, true, (142033/1000000)⟩⟩, ⟨.polynomial 21, [51, 35, 43, 44, 50, 19, 30], ⟨479, true, (3041/25000)⟩⟩]
def state20 : List Endpoint := [⟨479, true, (3041/25000)⟩, ⟨689, true, (142033/1000000)⟩, ⟨168, true, (146449/1000000)⟩, ⟨789, true, (55041/500000)⟩, ⟨357, true, (102077/500000)⟩, ⟨47, true, (135261/1000000)⟩, ⟨149, true, (11983/100000)⟩, ⟨489, true, (69197/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 49, [9, 55, 47], ⟨38, true, (469/1600)⟩⟩, ⟨.polynomial 23, [6, 55, 1], ⟨49, true, (349901/1000000)⟩⟩, ⟨.polynomial 27, [10, 49, 4], ⟨138, true, (359477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [37, 50, 58, 12, 8, 17, 22], ⟨467, true, (89117/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [38, 51, 59, 13, 2, 17, 11], ⟨469, true, (222829/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [38, 46, 61, 10, 20, 47, 43], ⟨579, true, (119253/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 45, 24, 10, 55, 49, 16], ⟨478, true, (74851/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [37, 8, 53, 54, 6, 23], ⟨36, true, (107127/1000000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (107127/1000000)⟩, ⟨478, true, (74851/500000)⟩, ⟨579, true, (119253/1000000)⟩, ⟨469, true, (222829/1000000)⟩, ⟨467, true, (89117/500000)⟩, ⟨138, true, (359477/1000000)⟩, ⟨49, true, (349901/1000000)⟩, ⟨38, true, (469/1600)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [37, 45, 1, 49, 59, 5], ⟨137, true, (133461/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [37, 12, 45, 46, 36, 8, 25], ⟨37, true, (62231/200000)⟩⟩, ⟨.polynomial 0, [2, 65, 57], ⟨38, true, (293127/1000000)⟩⟩, ⟨.polynomial 34, [1, 65, 56], ⟨39, true, (99431/200000)⟩⟩, ⟨.polynomial 35, [69, 66, 6], ⟨59, true, (305253/1000000)⟩⟩, ⟨.polynomial 36, [63, 61, 9], ⟨347, true, (182117/500000)⟩⟩, ⟨.polynomial 37, [64, 60, 9], ⟨349, true, (408829/1000000)⟩⟩, ⟨.polynomial 42, [56, 8, 52], ⟨148, true, (167851/500000)⟩⟩]
def state22 : List Endpoint := [⟨148, true, (167851/500000)⟩, ⟨349, true, (408829/1000000)⟩, ⟨347, true, (182117/500000)⟩, ⟨59, true, (305253/1000000)⟩, ⟨39, true, (99431/200000)⟩, ⟨38, true, (293127/1000000)⟩, ⟨37, true, (62231/200000)⟩, ⟨137, true, (133461/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨148, true, (167851/500000)⟩, ⟨349, true, (408829/1000000)⟩, ⟨347, true, (182117/500000)⟩, ⟨59, true, (305253/1000000)⟩, ⟨39, true, (99431/200000)⟩, ⟨38, true, (293127/1000000)⟩, ⟨37, true, (62231/200000)⟩, ⟨137, true, (133461/1000000)⟩, ⟨49, true, (349901/1000000)⟩, ⟨47, true, (135261/1000000)⟩, ⟨389, false, (343023824593/500000000000)⟩, ⟨135, false, (436617/500000)⟩, ⟨134, false, (874482078929/1000000000000)⟩, ⟨14, false, (375927/500000)⟩, ⟨38, false, (265086067789/500000000000)⟩, ⟨34, false, (410947582213/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125517921071/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (536547/1000000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 14, 21, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [5, 24, 4, 25, 10], ⟨36, true, (107129/1000000)⟩⟩, ⟨.polynomial 45, [3, 1, 28, 21, 13], ⟨478, true, (74857/500000)⟩⟩, ⟨.polynomial 14, [37, 22, 36, 31, 8, 25, 15], ⟨357, true, (204157/1000000)⟩⟩, ⟨.polynomial 48, [4, 35, 11, 28, 7, 22, 18], ⟨689, true, (142107/1000000)⟩⟩, ⟨.polynomial 49, [3, 36, 29], ⟨38, true, (293129/1000000)⟩⟩, ⟨.polynomial 29, [25, 3, 21], ⟨148, true, (167857/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [20, 31, 38, 5, 15, 8, 4], ⟨467, true, (89173/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [20, 27, 40, 16, 10, 28, 24], ⟨579, true, (59627/500000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (59627/500000)⟩, ⟨467, true, (89173/500000)⟩, ⟨148, true, (167857/500000)⟩, ⟨38, true, (293129/1000000)⟩, ⟨689, true, (142107/1000000)⟩, ⟨357, true, (204157/1000000)⟩, ⟨478, true, (74857/500000)⟩, ⟨36, true, (107129/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [19, 26, 15, 5, 35, 30, 2], ⟨478, true, (29949/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [19, 5, 33, 34, 4, 13], ⟨36, true, (10713/100000)⟩⟩, ⟨.polynomial 0, [0, 42, 35], ⟨38, true, (29313/100000)⟩⟩, ⟨.polynomial 35, [45, 42, 3], ⟨59, true, (152627/500000)⟩⟩, ⟨.polynomial 36, [40, 38, 5], ⟨347, true, (182173/500000)⟩⟩, ⟨.polynomial 42, [33, 4, 29], ⟨148, true, (67149/200000)⟩⟩, ⟨.polynomial 45, [1, 0, 41, 34, 26], ⟨478, true, (5991/40000)⟩⟩, ⟨.polynomial 29, [35, 0, 31], ⟨148, true, (13431/40000)⟩⟩]
def state24 : List Endpoint := [⟨148, true, (13431/40000)⟩, ⟨478, true, (5991/40000)⟩, ⟨148, true, (67149/200000)⟩, ⟨347, true, (182173/500000)⟩, ⟨59, true, (152627/500000)⟩, ⟨38, true, (29313/100000)⟩, ⟨36, true, (10713/100000)⟩, ⟨478, true, (29949/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [30, 41, 48, 6, 25, 3, 1], ⟨467, true, (89189/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [29, 37, 24, 4, 44, 1], ⟨478, true, (37447/250000)⟩⟩, ⟨.polynomial 36, [46, 44, 1], ⟨347, true, (182189/500000)⟩⟩, ⟨.polynomial 42, [39, 1, 35], ⟨148, true, (83947/250000)⟩⟩, ⟨.polynomial 45, [1, 0, 47, 40, 32], ⟨478, true, (74903/500000)⟩⟩, ⟨.polynomial 29, [41, 0, 37], ⟨148, true, (167903/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [36, 47, 54, 12, 31, 3, 1], ⟨467, true, (17839/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [35, 43, 30, 4, 50, 1], ⟨478, true, (149813/1000000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (149813/1000000)⟩, ⟨467, true, (17839/100000)⟩, ⟨148, true, (167903/500000)⟩, ⟨478, true, (74903/500000)⟩, ⟨148, true, (83947/250000)⟩, ⟨347, true, (182189/500000)⟩, ⟨478, true, (37447/250000)⟩, ⟨467, true, (89189/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨478, true, (149813/1000000)⟩, ⟨467, true, (17839/100000)⟩, ⟨59, true, (152627/500000)⟩, ⟨38, true, (29313/100000)⟩, ⟨36, true, (10713/100000)⟩, ⟨137, true, (133461/1000000)⟩, ⟨47, true, (135261/1000000)⟩, ⟨134, false, (874482078929/1000000000000)⟩, ⟨38, false, (265086067789/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 12, 13, 14, 31, 33, 36, 38, 40, 44, 49, 50, 51, 52, 53, 54, 55, 56, 58] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 36, [14, 12, 1], ⟨347, true, (36439/100000)⟩⟩, ⟨.polynomial 42, [11, 1, 10], ⟨148, true, (335813/1000000)⟩⟩, ⟨.polynomial 45, [1, 0, 15, 12, 9], ⟨478, true, (149821/1000000)⟩⟩, ⟨.polynomial 29, [13, 0, 12], ⟨148, true, (335821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [12, 15, 22, 8, 10, 3, 1], ⟨467, true, (35679/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [12, 15, 10, 4, 18, 1], ⟨478, true, (2341/15625)⟩⟩, ⟨.polynomial 36, [20, 18, 1], ⟨347, true, (72879/200000)⟩⟩, ⟨.polynomial 42, [17, 1, 16], ⟨148, true, (20989/62500)⟩⟩]
def state26 : List Endpoint := [⟨148, true, (20989/62500)⟩, ⟨347, true, (72879/200000)⟩, ⟨478, true, (2341/15625)⟩, ⟨467, true, (35679/200000)⟩, ⟨148, true, (335821/1000000)⟩, ⟨478, true, (149821/1000000)⟩, ⟨148, true, (335813/1000000)⟩, ⟨347, true, (36439/100000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [1, 0, 21, 18, 15], ⟨478, true, (149827/1000000)⟩⟩, ⟨.polynomial 29, [19, 0, 18], ⟨148, true, (335827/1000000)⟩⟩]
def state27 : List Endpoint := [⟨148, true, (335827/1000000)⟩, ⟨478, true, (149827/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-29313/100000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-152627/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-335827/1000000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
namespace CoordinateRelation23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (29313/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((29313/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (152627/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((152627/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (335827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((335827/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation23.terms (by simpa [CoordinateRelation23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((62089/500000),(467861/1000000)), ((7733/62500),(464669/1000000)), ((537293/1000000),(872637/1000000)), ((537293/1000000),(872637/1000000)), ((537293/1000000),(872637/1000000)), ((537293/1000000),(437911/500000)), ((112491/250000),(208417/250000)), ((62089/500000),(462749/1000000)), ((146781/1000000),(68709/125000)), ((109947/250000),(97797/125000)), ((74371/100000),1), ((71253/500000),(537679/1000000)), ((7733/62500),(524173/1000000)), ((74371/100000),1)]

def box0 : Box := [((124073/1000000),(93649/200000)), ((61847/500000),(465521/1000000)), ((536547/1000000),(872841/1000000)), ((67107/125000),(436617/500000)), ((536547/1000000),(436617/500000)), ((536547/1000000),(875927/1000000)), ((22489/50000),(834213/1000000)), ((124141/1000000),(466093/1000000)), ((18051/125000),(275267/500000)), ((438389/1000000),(782539/1000000)), ((742039/1000000),1), ((14187/100000),(269051/500000)), ((61847/500000),(262371/500000)), ((742039/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(14187/100000)⟩, ⟨1,12,false,(262371/500000)⟩, ⟨2,2,false,(872841/1000000)⟩, ⟨3,3,true,(67107/125000)⟩, ⟨4,11,false,(269051/500000)⟩, ⟨5,7,true,(124141/1000000)⟩, ⟨6,6,false,(834213/1000000)⟩, ⟨7,9,false,(782539/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124141/1000000),(93649/200000)), ((61847/500000),(465521/1000000)), ((536547/1000000),(872841/1000000)), ((67107/125000),(436617/500000)), ((536547/1000000),(872841/1000000)), ((67107/125000),(875859/1000000)), ((22489/50000),(834213/1000000)), ((124141/1000000),(232101/500000)), ((14543/100000),(550269/1000000)), ((438389/1000000),(782539/1000000)), ((742039/1000000),1), ((14187/100000),(269051/500000)), ((30929/250000),(262371/500000)), ((742039/1000000),1)]
def cutGroup1 : List Cut := [⟨8,8,false,(550269/1000000)⟩, ⟨9,7,false,(232101/500000)⟩, ⟨10,8,true,(14543/100000)⟩, ⟨11,5,true,(67107/125000)⟩, ⟨12,4,false,(872841/1000000)⟩, ⟨13,0,true,(124141/1000000)⟩, ⟨14,5,false,(875859/1000000)⟩, ⟨15,12,true,(30929/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124141/1000000),(467993/1000000)), ((30929/250000),(11623/25000)), ((536547/1000000),(872841/1000000)), ((67107/125000),(872841/1000000)), ((67107/125000),(872841/1000000)), ((67107/125000),(875859/1000000)), ((449857/1000000),(834213/1000000)), ((124141/1000000),(232101/500000)), ((14543/100000),(550269/1000000)), ((27433/62500),(782539/1000000)), ((371533/500000),1), ((14187/100000),(269051/500000)), ((30929/250000),(262371/500000)), ((742039/1000000),1)]
def cutGroup2 : List Cut := [⟨16,1,true,(30929/250000)⟩, ⟨17,3,false,(872841/1000000)⟩, ⟨17,4,true,(67107/125000)⟩, ⟨18,0,false,(467993/1000000)⟩, ⟨19,1,false,(11623/25000)⟩, ⟨20,6,true,(449857/1000000)⟩, ⟨21,9,true,(27433/62500)⟩, ⟨22,10,true,(371533/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124141/1000000),(467993/1000000)), ((30929/250000),(11623/25000)), ((67107/125000),(436351/500000)), ((53711/100000),(872841/1000000)), ((67107/125000),(872841/1000000)), ((67107/125000),(875859/1000000)), ((449857/1000000),(834213/1000000)), ((124167/1000000),(232101/500000)), ((14543/100000),(550269/1000000)), ((27433/62500),(782539/1000000)), ((371533/500000),1), ((35569/250000),(53779/100000)), ((30929/250000),(262161/500000)), ((371533/500000),1)]
def cutGroup3 : List Cut := [⟨22,13,true,(371533/500000)⟩, ⟨23,2,true,(67107/125000)⟩, ⟨0,11,true,(35569/250000)⟩, ⟨1,12,false,(262161/500000)⟩, ⟨2,2,false,(436351/500000)⟩, ⟨3,3,true,(53711/100000)⟩, ⟨4,11,false,(53779/100000)⟩, ⟨5,7,true,(124167/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124167/1000000),(467993/1000000)), ((30929/250000),(11623/25000)), ((67107/125000),(436351/500000)), ((53711/100000),(872841/1000000)), ((67107/125000),(436351/500000)), ((53711/100000),(875859/1000000)), ((449857/1000000),(166771/200000)), ((124167/1000000),(231587/500000)), ((36541/250000),(549831/1000000)), ((27433/62500),(782421/1000000)), ((371533/500000),1), ((35569/250000),(53779/100000)), ((30929/250000),(262161/500000)), ((371533/500000),1)]
def cutGroup4 : List Cut := [⟨6,6,false,(166771/200000)⟩, ⟨7,9,false,(782421/1000000)⟩, ⟨8,8,false,(549831/1000000)⟩, ⟨9,7,false,(231587/500000)⟩, ⟨10,8,true,(36541/250000)⟩, ⟨11,5,true,(53711/100000)⟩, ⟨12,4,false,(436351/500000)⟩, ⟨13,0,true,(124167/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124167/1000000),(7311/15625)), ((30929/250000),(464753/1000000)), ((67107/125000),(436351/500000)), ((53711/100000),(436351/500000)), ((53711/100000),(436351/500000)), ((53711/100000),(875833/1000000)), ((224963/500000),(166771/200000)), ((124167/1000000),(231587/500000)), ((36541/250000),(549831/1000000)), ((219741/500000),(782421/1000000)), ((74349/100000),1), ((35569/250000),(53779/100000)), ((30929/250000),(262161/500000)), ((371533/500000),1)]
def cutGroup5 : List Cut := [⟨14,5,false,(875833/1000000)⟩, ⟨17,3,false,(436351/500000)⟩, ⟨17,4,true,(53711/100000)⟩, ⟨18,0,false,(7311/15625)⟩, ⟨19,1,false,(464753/1000000)⟩, ⟨20,6,true,(224963/500000)⟩, ⟨21,9,true,(219741/500000)⟩, ⟨22,10,true,(74349/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124167/1000000),(7311/15625)), ((30929/250000),(464753/1000000)), ((53711/100000),(872637/1000000)), ((537293/1000000),(436351/500000)), ((53711/100000),(436351/500000)), ((53711/100000),(875833/1000000)), ((224963/500000),(166771/200000)), ((62089/500000),(231587/500000)), ((36541/250000),(549831/1000000)), ((219741/500000),(782421/1000000)), ((74349/100000),1), ((71253/500000),(537679/1000000)), ((30929/250000),(524173/1000000)), ((74349/100000),1)]
def cutGroup6 : List Cut := [⟨22,13,true,(74349/100000)⟩, ⟨23,2,true,(53711/100000)⟩, ⟨0,11,true,(71253/500000)⟩, ⟨1,12,false,(524173/1000000)⟩, ⟨2,2,false,(872637/1000000)⟩, ⟨3,3,true,(537293/1000000)⟩, ⟨4,11,false,(537679/1000000)⟩, ⟨5,7,true,(62089/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62089/500000),(7311/15625)), ((30929/250000),(464753/1000000)), ((53711/100000),(872637/1000000)), ((537293/1000000),(436351/500000)), ((53711/100000),(872637/1000000)), ((537293/1000000),(875833/1000000)), ((224963/500000),(208417/250000)), ((62089/500000),(462749/1000000)), ((146781/1000000),(68709/125000)), ((219741/500000),(97797/125000)), ((74349/100000),1), ((71253/500000),(537679/1000000)), ((30929/250000),(524173/1000000)), ((74349/100000),1)]
def cutGroup7 : List Cut := [⟨6,6,false,(208417/250000)⟩, ⟨7,9,false,(97797/125000)⟩, ⟨8,8,false,(68709/125000)⟩, ⟨9,7,false,(462749/1000000)⟩, ⟨10,8,true,(146781/1000000)⟩, ⟨11,5,true,(537293/1000000)⟩, ⟨12,4,false,(872637/1000000)⟩, ⟨13,0,true,(62089/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62089/500000),(467861/1000000)), ((7733/62500),(464669/1000000)), ((53711/100000),(872637/1000000)), ((537293/1000000),(872637/1000000)), ((537293/1000000),(872637/1000000)), ((537293/1000000),(437911/500000)), ((112491/250000),(208417/250000)), ((62089/500000),(462749/1000000)), ((146781/1000000),(68709/125000)), ((219741/500000),(97797/125000)), ((74349/100000),1), ((71253/500000),(537679/1000000)), ((7733/62500),(524173/1000000)), ((74349/100000),1)]
def cutGroup8 : List Cut := [⟨14,5,false,(437911/500000)⟩, ⟨15,12,true,(7733/62500)⟩, ⟨16,1,true,(7733/62500)⟩, ⟨17,3,false,(872637/1000000)⟩, ⟨17,4,true,(537293/1000000)⟩, ⟨18,0,false,(467861/1000000)⟩, ⟨19,1,false,(464669/1000000)⟩, ⟨20,6,true,(112491/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨21,9,true,(109947/250000)⟩, ⟨22,10,true,(74371/100000)⟩, ⟨22,13,true,(74371/100000)⟩, ⟨23,2,true,(537293/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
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
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  exact coordinate_bounds p hbox hs hstate27


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmppm
