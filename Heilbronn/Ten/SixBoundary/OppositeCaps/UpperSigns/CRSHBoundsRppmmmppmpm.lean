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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmppmp

/-! The scalar contradiction of the CR/SH route BoundsRppmmmppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmppmpm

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((12729697/138050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1054766409963/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((282955629/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-3321259/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((203855508517/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((1982585727/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-251765029149/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1551837136881/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,9,0) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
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
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (321200918117/605000000000)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨34, true, (86487107579219/251000000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (52010516277/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52010516277/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (116477067/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((116477067/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52010827517/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52010827517/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (11600889017/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((11600889017/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52680584873/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52680584873/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52010516277/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52010516277/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (164508751151461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((164508751151461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (561942702219/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((561942702219/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (143682123/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((143682123/251000000))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 4 5 1 false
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
    floor_seed hs (3,5,1) true (13399110983/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-13399110983/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (134522933/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-134522933/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (86487107579219/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-86487107579219/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(-1,[346, 89]), (1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,2,4,8⟩
def clause : Clause := [[(-1,[12, 148]), (-1,[14, 128]), (1,[18, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 8 0 3 4 1
def clause : Clause := [[(1,[34, 128]), (-1,[134, 28]), (-1,[14, 238]), (-1,[13, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 0 2 4 5
def clause : Clause := [[(1,[24, 568]), (-1,[245, 68]), (-1,[45, 268]), (-1,[25, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def terms : SignedPoly := earSupportTerms (2,0,1,9,8) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 0 1 9 8 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [90, 78, 87, 80, 27], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 1, [86, 78, 85, 80, 20], ⟨37, true, (124941/1000000)⟩⟩, ⟨.polynomial 2, [94, 68, 92, 72, 29], ⟨123, true, (21969/200000)⟩⟩, ⟨.polynomial 3, [93, 67, 90, 69, 13], ⟨24, true, (26233/125000)⟩⟩, ⟨.polynomial 4, [88, 58, 86, 62, 27], ⟨358, true, (50219/500000)⟩⟩, ⟨.polynomial 5, [62, 52, 61, 55, 11], ⟨136, true, (109609/1000000)⟩⟩, ⟨.polynomial 6, [2, 45, 86, 70, 19], ⟨48, true, (38903/250000)⟩⟩, ⟨.polynomial 7, [97, 64, 87, 4, 20], ⟨13, true, (108601/1000000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (108601/1000000)⟩, ⟨48, true, (38903/250000)⟩, ⟨136, true, (109609/1000000)⟩, ⟨358, true, (50219/500000)⟩, ⟨24, true, (26233/125000)⟩, ⟨123, true, (21969/200000)⟩, ⟨37, true, (124941/1000000)⟩, ⟨18, true, (125347/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 39, 69, 48, 10], ⟨127, true, (6291/62500)⟩⟩, ⟨.polynomial 9, [66, 45, 59, 52, 14], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [67, 41, 61, 50, 12], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 11, [67, 82, 58, 4, 64, 84, 32], ⟨469, true, (1181/10000)⟩⟩, ⟨.polynomial 12, [52, 56, 43, 65, 51, 57, 15], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 13, [76, 52, 72, 56, 75, 53, 26], ⟨578, true, (98519/1000000)⟩⟩, ⟨.polynomial 14, [60, 4, 58, 54, 59, 53, 21], ⟨789, true, (95159/1000000)⟩⟩, ⟨.polynomial 15, [81, 88, 95, 75, 105, 53, 42], ⟨168, true, (6119/50000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (6119/50000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨578, true, (98519/1000000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨469, true, (1181/10000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (6291/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 89, 97, 64, 100, 54, 39], ⟨568, true, (103983/1000000)⟩⟩, ⟨.polynomial 17, [87, 49, 83, 64, 14, 5, 24], ⟨269, true, (1003/6250)⟩⟩, ⟨.polynomial 18, [103, 49, 98, 64, 10, 5, 25], ⟨78, true, (139347/1000000)⟩⟩, ⟨.polynomial 19, [77, 49, 62, 64, 76, 53, 24], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 20, [99, 92, 0], ⟨49, true, (57169/200000)⟩⟩, ⟨.polynomial 21, [98, 2, 7], ⟨58, true, (165433/500000)⟩⟩, ⟨.polynomial 22, [3, 94, 7], ⟨89, true, (163753/500000)⟩⟩, ⟨.polynomial 23, [83, 5, 51], ⟨289, true, (4331/12500)⟩⟩]
def state2 : List Endpoint := [⟨289, true, (4331/12500)⟩, ⟨89, true, (163753/500000)⟩, ⟨58, true, (165433/500000)⟩, ⟨49, true, (57169/200000)⟩, ⟨479, true, (19969/200000)⟩, ⟨78, true, (139347/1000000)⟩, ⟨269, true, (1003/6250)⟩, ⟨568, true, (103983/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [31, 13, 64], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 25, [81, 72, 13], ⟨349, true, (3041/10000)⟩⟩, ⟨.polynomial 26, [20, 74, 10], ⟨138, true, (324989/1000000)⟩⟩, ⟨.polynomial 27, [67, 14, 58], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 28, [108, 47], ⟨15, true, (401/4000)⟩⟩, ⟨.polynomial 29, [84, 37], ⟨357, true, (38111/250000)⟩⟩, ⟨.polynomial 30, [2, 30], ⟨489, true, (97267/1000000)⟩⟩, ⟨.polynomial 31, [101], ⟨123, true, (279/1000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨489, true, (97267/1000000)⟩, ⟨357, true, (38111/250000)⟩, ⟨15, true, (401/4000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (324989/1000000)⟩, ⟨349, true, (3041/10000)⟩, ⟨347, false, (331661/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [89], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [59, 96, 110, 121, 26, 97, 75], ⟨478, true, (31627/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,5, false⟩, [59, 94, 107, 123, 60, 50], ⟨56, false, (703799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [60, 95, 108, 124, 59, 50], ⟨69, false, (10593/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [61, 96, 109, 125, 122, 45], ⟨269, false, (57659/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 97, 110, 126, 118, 104, 79], ⟨456, true, (136323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [63, 98, 111, 127, 15, 14], ⟨689, true, (109497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [60, 87, 112, 122, 119, 96, 11], ⟨146, true, (4387/12500)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (4387/12500)⟩, ⟨689, true, (109497/1000000)⟩, ⟨456, true, (136323/1000000)⟩, ⟨269, false, (57659/100000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨478, true, (31627/250000)⟩, ⟨145, false, (153/500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, true, (4387/12500)⟩, ⟨689, true, (109497/1000000)⟩, ⟨456, true, (136323/1000000)⟩, ⟨269, false, (57659/100000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨478, true, (31627/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (97267/1000000)⟩, ⟨357, true, (38111/250000)⟩, ⟨15, true, (401/4000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (324989/1000000)⟩, ⟨349, true, (3041/10000)⟩, ⟨347, false, (331661/500000)⟩, ⟨58, true, (165433/500000)⟩, ⟨49, true, (57169/200000)⟩, ⟨78, true, (139347/1000000)⟩, ⟨568, true, (103983/1000000)⟩, ⟨168, true, (6119/50000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (6291/62500)⟩, ⟨13, true, (108601/1000000)⟩, ⟨358, true, (50219/500000)⟩, ⟨37, true, (124941/1000000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 23, 24, 25, 29, 30, 31, 32, 35, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 65, 67, 69, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 85, 87, 88, 89, 92, 94, 95, 96, 97, 100, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 127, 130, 131, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [47, 66, 83, 92, 88, 70, 6], ⟨467, true, (129327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [48, 67, 84, 93, 18, 15, 10], ⟨469, true, (81353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 68, 85, 94, 88, 24, 55], ⟨167, true, (97497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [49, 67, 85, 30, 19, 29, 58], ⟨578, true, (6009/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [49, 64, 90, 92, 87, 63, 24], ⟨678, true, (24157/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 61, 89, 92, 90, 62, 59], ⟨179, true, (58789/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [49, 2, 24, 93, 53, 38], ⟨378, false, (121689/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 59, 89, 91, 97, 9, 68], ⟨457, true, (62229/500000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (62229/500000)⟩, ⟨378, false, (121689/250000)⟩, ⟨179, true, (58789/500000)⟩, ⟨678, true, (24157/250000)⟩, ⟨578, true, (6009/50000)⟩, ⟨167, true, (97497/1000000)⟩, ⟨469, true, (81353/500000)⟩, ⟨467, true, (129327/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 60, 90, 92, 24, 27, 63], ⟨578, true, (3973/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 80, 85, 89, 105, 102, 99], ⟨56, true, (157603/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 81, 86, 90, 84, 20, 2], ⟨567, true, (105809/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [51, 70, 84, 87, 106, 100, 39], ⟨16, true, (123767/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [51, 70, 36, 86, 87, 74, 24], ⟨478, true, (17137/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [48, 73, 35, 83, 21, 90], ⟨127, true, (103089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [29, 13, 81, 85, 22, 91, 0], ⟨126, true, (198079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [30, 14, 82, 86, 87, 37], ⟨136, true, (114149/1000000)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (114149/1000000)⟩, ⟨126, true, (198079/1000000)⟩, ⟨127, true, (103089/1000000)⟩, ⟨478, true, (17137/125000)⟩, ⟨16, true, (123767/1000000)⟩, ⟨567, true, (105809/1000000)⟩, ⟨56, true, (157603/500000)⟩, ⟨578, true, (3973/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [49, 74, 38, 26, 113, 112, 111], ⟨27, true, (118501/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [10, 12, 83, 84, 114, 0, 111], ⟨26, true, (133409/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [49, 71, 5, 78, 53, 87], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [50, 72, 6, 79, 91, 32], ⟨137, true, (125853/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [50, 73, 11, 78, 116, 115, 114], ⟨27, true, (67453/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 74, 12, 79, 114, 46, 112], ⟨37, true, (87969/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [52, 75, 13, 80, 12, 10, 105], ⟨67, true, (12277/100000)⟩⟩, ⟨.polynomial 33, [2, 110, 97], ⟨25, true, (160453/500000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (160453/500000)⟩, ⟨67, true, (12277/100000)⟩, ⟨37, true, (87969/500000)⟩, ⟨27, true, (67453/500000)⟩, ⟨137, true, (125853/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨26, true, (133409/1000000)⟩, ⟨27, true, (118501/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨25, true, (160453/500000)⟩, ⟨67, true, (12277/100000)⟩, ⟨37, true, (87969/500000)⟩, ⟨27, true, (67453/500000)⟩, ⟨137, true, (125853/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨26, true, (133409/1000000)⟩, ⟨136, true, (114149/1000000)⟩, ⟨126, true, (198079/1000000)⟩, ⟨478, true, (17137/125000)⟩, ⟨567, true, (105809/1000000)⟩, ⟨578, true, (3973/31250)⟩, ⟨457, true, (62229/500000)⟩, ⟨179, true, (58789/500000)⟩, ⟨678, true, (24157/250000)⟩, ⟨167, true, (97497/1000000)⟩, ⟨469, true, (81353/500000)⟩, ⟨467, true, (129327/1000000)⟩, ⟨146, true, (4387/12500)⟩, ⟨689, true, (109497/1000000)⟩, ⟨456, true, (136323/1000000)⟩, ⟨269, false, (57659/100000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (401/4000)⟩, ⟨78, true, (139347/1000000)⟩, ⟨168, true, (6119/50000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 35, 42, 44, 45, 47, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 117, 119, 121] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 34, [6, 78, 68], ⟨28, true, (319409/1000000)⟩⟩, ⟨.polynomial 35, [3, 78, 61], ⟨39, true, (180969/500000)⟩⟩, ⟨.polynomial 36, [84, 83, 14], ⟨45, true, (155229/500000)⟩⟩, ⟨.polynomial 37, [84, 30, 14], ⟨58, true, (359483/1000000)⟩⟩, ⟨.polynomial 38, [5, 81, 55], ⟨69, true, (30877/100000)⟩⟩, ⟨.polynomial 39, [13, 73, 33], ⟨128, true, (413459/1000000)⟩⟩, ⟨.polynomial 40, [72, 69, 23], ⟨347, true, (315327/1000000)⟩⟩, ⟨.polynomial 41, [73, 68, 23], ⟨349, true, (174353/500000)⟩⟩]
def state8 : List Endpoint := [⟨349, true, (174353/500000)⟩, ⟨347, true, (315327/1000000)⟩, ⟨128, true, (413459/1000000)⟩, ⟨69, true, (30877/100000)⟩, ⟨58, true, (359483/1000000)⟩, ⟨45, true, (155229/500000)⟩, ⟨39, true, (180969/500000)⟩, ⟨28, true, (319409/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [15, 70, 36], ⟨138, true, (329529/1000000)⟩⟩, ⟨.polynomial 43, [13, 69, 22], ⟨139, true, (336431/1000000)⟩⟩, ⟨.polynomial 44, [73, 72, 24], ⟨378, true, (70657/250000)⟩⟩, ⟨.polynomial 45, [73, 72, 30], ⟨389, true, (295497/1000000)⟩⟩, ⟨.polynomial 46, [68, 21, 64], ⟨148, true, (40387/125000)⟩⟩, ⟨.polynomial 47, [67, 24, 65], ⟨158, true, (19571/62500)⟩⟩, ⟨.polynomial 48, [29, 27, 65], ⟨169, true, (12323/40000)⟩⟩, ⟨.polynomial 49, [67, 28, 44], ⟨189, true, (305737/1000000)⟩⟩]
def state9 : List Endpoint := [⟨189, true, (305737/1000000)⟩, ⟨169, true, (12323/40000)⟩, ⟨158, true, (19571/62500)⟩, ⟨148, true, (40387/125000)⟩, ⟨389, true, (295497/1000000)⟩, ⟨378, true, (70657/250000)⟩, ⟨139, true, (336431/1000000)⟩, ⟨138, true, (329529/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [83, 79, 82, 20, 21], ⟨136, true, (117573/1000000)⟩⟩, ⟨.polynomial 51, [75, 47, 74, 4, 41], ⟨489, true, (132523/1000000)⟩⟩, ⟨.polynomial 52, [15, 71, 44, 75, 42], ⟨59, true, (124823/1000000)⟩⟩, ⟨.polynomial 53, [77, 72, 76, 5, 43], ⟨589, true, (123433/1000000)⟩⟩, ⟨.polynomial 7, [105, 87, 103, 45, 62], ⟨13, true, (81223/500000)⟩⟩, ⟨.polynomial 54, [106, 8, 104, 15, 63], ⟨18, true, (165891/1000000)⟩⟩, ⟨.polynomial 8, [94, 74, 16, 78, 55], ⟨127, true, (117263/1000000)⟩⟩, ⟨.polynomial 9, [90, 76, 13, 82, 58], ⟨149, true, (60521/500000)⟩⟩]
def state10 : List Endpoint := [⟨149, true, (60521/500000)⟩, ⟨127, true, (117263/1000000)⟩, ⟨18, true, (165891/1000000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (123433/1000000)⟩, ⟨59, true, (124823/1000000)⟩, ⟨489, true, (132523/1000000)⟩, ⟨136, true, (117573/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [91, 76, 15, 80, 57], ⟨137, true, (126413/1000000)⟩⟩, ⟨.polynomial 55, [18, 6, 85, 22, 17, 106, 72], ⟨479, true, (57423/500000)⟩⟩, ⟨.polynomial 56, [15, 7, 14, 107, 86, 22, 73], ⟨789, true, (21949/200000)⟩⟩, ⟨.polynomial 57, [80, 109, 3, 108, 84, 107, 51], ⟨79, true, (23329/250000)⟩⟩, ⟨.polynomial 58, [95, 27, 111, 102, 7, 98, 68], ⟨34, true, (350327/1000000)⟩⟩, ⟨.polynomial 59, [90, 28, 24, 103, 27, 97, 68], ⟨36, true, (21011/200000)⟩⟩, ⟨.polynomial 60, [58, 22, 14, 96, 15, 95, 67], ⟨689, true, (14227/125000)⟩⟩, ⟨.polynomial 61, [104, 14, 51, 56, 102, 95, 68], ⟨256, true, (123557/1000000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (123557/1000000)⟩, ⟨689, true, (14227/125000)⟩, ⟨36, true, (21011/200000)⟩, ⟨34, true, (350327/1000000)⟩, ⟨79, true, (23329/250000)⟩, ⟨789, true, (21949/200000)⟩, ⟨479, true, (57423/500000)⟩, ⟨137, true, (126413/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [117, 87, 10, 103, 31, 50, 72], ⟨46, true, (81427/500000)⟩⟩, ⟨.polynomial 63, [106, 111, 30, 101, 33, 88, 83], ⟨568, true, (13563/125000)⟩⟩, ⟨.polynomial 64, [101, 112, 117, 96, 13, 89, 82], ⟨168, true, (12581/100000)⟩⟩, ⟨.polynomial 17, [111, 20, 107, 96, 60, 51, 72], ⟨269, true, (103363/500000)⟩⟩, ⟨.polynomial 18, [7, 88, 119, 25, 15, 45, 73], ⟨78, true, (4767/31250)⟩⟩, ⟨.polynomial 65, [7, 4, 103], ⟨34, true, (360909/1000000)⟩⟩, ⟨.polynomial 66, [8, 116, 100], ⟨38, true, (58211/200000)⟩⟩, ⟨.polynomial 20, [121, 11, 13], ⟨49, true, (150581/500000)⟩⟩]
def state12 : List Endpoint := [⟨49, true, (150581/500000)⟩, ⟨38, true, (58211/200000)⟩, ⟨34, true, (360909/1000000)⟩, ⟨78, true, (4767/31250)⟩, ⟨269, true, (103363/500000)⟩, ⟨168, true, (12581/100000)⟩, ⟨568, true, (13563/125000)⟩, ⟨46, true, (81427/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨49, true, (150581/500000)⟩, ⟨38, true, (58211/200000)⟩, ⟨34, true, (360909/1000000)⟩, ⟨78, true, (4767/31250)⟩, ⟨269, true, (103363/500000)⟩, ⟨168, true, (12581/100000)⟩, ⟨568, true, (13563/125000)⟩, ⟨256, true, (123557/1000000)⟩, ⟨689, true, (14227/125000)⟩, ⟨36, true, (21011/200000)⟩, ⟨79, true, (23329/250000)⟩, ⟨789, true, (21949/200000)⟩, ⟨137, true, (126413/1000000)⟩, ⟨149, true, (60521/500000)⟩, ⟨127, true, (117263/1000000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (123433/1000000)⟩, ⟨489, true, (132523/1000000)⟩, ⟨136, true, (117573/1000000)⟩, ⟨169, true, (12323/40000)⟩, ⟨148, true, (40387/125000)⟩, ⟨349, true, (174353/500000)⟩, ⟨347, true, (315327/1000000)⟩, ⟨45, true, (155229/500000)⟩, ⟨28, true, (319409/1000000)⟩, ⟨25, true, (160453/500000)⟩, ⟨67, true, (12277/100000)⟩, ⟨37, true, (87969/500000)⟩, ⟨27, true, (67453/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨26, true, (133409/1000000)⟩, ⟨478, true, (17137/125000)⟩, ⟨567, true, (105809/1000000)⟩, ⟨578, true, (3973/31250)⟩, ⟨269, false, (57659/100000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (401/4000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22, 23, 25, 27, 32, 33, 37, 39, 40, 41, 42, 43, 45, 46, 49, 50, 51, 61, 62, 63, 64, 65, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [87, 3, 33], ⟨58, true, (9317/25000)⟩⟩, ⟨.polynomial 22, [4, 11, 12], ⟨89, true, (71121/200000)⟩⟩, ⟨.polynomial 67, [9, 77, 8], ⟨258, true, (325061/1000000)⟩⟩, ⟨.polynomial 23, [78, 7, 11], ⟨289, true, (206771/500000)⟩⟩, ⟨.polynomial 26, [22, 73, 9], ⟨138, true, (336383/1000000)⟩⟩, ⟨.polynomial 68, [24, 39], ⟨129, true, (26887/200000)⟩⟩, ⟨.polynomial 29, [28, 53], ⟨357, true, (172293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 82, 91, 37, 30, 87, 72], ⟨456, true, (70717/500000)⟩⟩]
def state13 : List Endpoint := [⟨456, true, (70717/500000)⟩, ⟨357, true, (172293/1000000)⟩, ⟨129, true, (26887/200000)⟩, ⟨138, true, (336383/1000000)⟩, ⟨289, true, (206771/500000)⟩, ⟨258, true, (325061/1000000)⟩, ⟨89, true, (71121/200000)⟩, ⟨58, true, (9317/25000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [65, 83, 92, 38, 7, 5], ⟨568, true, (28339/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [66, 84, 93, 39, 7, 5], ⟨689, true, (124957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [66, 3, 97, 37, 65, 53], ⟨378, false, (482669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 80, 95, 20, 100, 85, 31], ⟨146, true, (14237/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [67, 81, 96, 21, 100, 34, 43], ⟨467, true, (69019/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [68, 82, 97, 22, 13, 34, 30], ⟨469, true, (19621/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 83, 98, 23, 100, 26, 73], ⟨167, true, (98529/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [69, 78, 101, 103, 99, 77, 20], ⟨678, true, (24263/250000)⟩⟩]
def state14 : List Endpoint := [⟨678, true, (24263/250000)⟩, ⟨167, true, (98529/1000000)⟩, ⟨469, true, (19621/100000)⟩, ⟨467, true, (69019/500000)⟩, ⟨146, true, (14237/40000)⟩, ⟨378, false, (482669/1000000)⟩, ⟨689, true, (124957/1000000)⟩, ⟨568, true, (28339/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [52, 48, 42, 103, 101, 76, 35], ⟨179, true, (6071/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [52, 75, 27, 43, 40, 9, 81], ⟨457, true, (129497/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [53, 76, 28, 44, 17, 9, 34], ⟨578, true, (75377/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 92, 97, 101, 44, 109, 42], ⟨56, true, (42963/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 93, 98, 102, 96, 13, 2], ⟨567, true, (27329/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [71, 82, 35, 97, 98, 86, 41], ⟨478, true, (139829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [51, 9, 92, 95, 37, 111, 108], ⟨16, true, (26891/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [52, 10, 93, 96, 97, 35], ⟨136, true, (117653/1000000)⟩⟩]
def state15 : List Endpoint := [⟨136, true, (117653/1000000)⟩, ⟨16, true, (26891/200000)⟩, ⟨478, true, (139829/1000000)⟩, ⟨567, true, (27329/250000)⟩, ⟨56, true, (42963/125000)⟩, ⟨578, true, (75377/500000)⟩, ⟨457, true, (129497/1000000)⟩, ⟨179, true, (6071/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [69, 10, 92, 97, 62, 103, 18], ⟨126, true, (53507/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [14, 9, 94, 95, 117, 53, 49], ⟨26, true, (72349/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [68, 85, 4, 89, 100, 21], ⟨137, true, (6363/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [68, 86, 8, 88, 52, 118, 51], ⟨27, true, (144179/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [69, 87, 9, 89, 118, 43, 29], ⟨37, true, (219009/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [70, 88, 10, 90, 9, 6, 113], ⟨67, true, (32203/250000)⟩⟩, ⟨.polynomial 69, [54, 78], ⟨29, true, (102469/1000000)⟩⟩, ⟨.polynomial 33, [3, 118, 107], ⟨25, true, (330179/1000000)⟩⟩]
def state16 : List Endpoint := [⟨25, true, (330179/1000000)⟩, ⟨29, true, (102469/1000000)⟩, ⟨67, true, (32203/250000)⟩, ⟨37, true, (219009/1000000)⟩, ⟨27, true, (144179/1000000)⟩, ⟨137, true, (6363/50000)⟩, ⟨26, true, (72349/500000)⟩, ⟨126, true, (53507/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨25, true, (330179/1000000)⟩, ⟨29, true, (102469/1000000)⟩, ⟨67, true, (32203/250000)⟩, ⟨37, true, (219009/1000000)⟩, ⟨27, true, (144179/1000000)⟩, ⟨137, true, (6363/50000)⟩, ⟨26, true, (72349/500000)⟩, ⟨126, true, (53507/250000)⟩, ⟨136, true, (117653/1000000)⟩, ⟨478, true, (139829/1000000)⟩, ⟨567, true, (27329/250000)⟩, ⟨578, true, (75377/500000)⟩, ⟨457, true, (129497/1000000)⟩, ⟨179, true, (6071/50000)⟩, ⟨678, true, (24263/250000)⟩, ⟨167, true, (98529/1000000)⟩, ⟨469, true, (19621/100000)⟩, ⟨467, true, (69019/500000)⟩, ⟨146, true, (14237/40000)⟩, ⟨689, true, (124957/1000000)⟩, ⟨568, true, (28339/250000)⟩, ⟨456, true, (70717/500000)⟩, ⟨89, true, (71121/200000)⟩, ⟨34, true, (360909/1000000)⟩, ⟨78, true, (4767/31250)⟩, ⟨269, true, (103363/500000)⟩, ⟨168, true, (12581/100000)⟩, ⟨256, true, (123557/1000000)⟩, ⟨79, true, (23329/250000)⟩, ⟨149, true, (60521/500000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨269, false, (57659/100000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (401/4000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 30, 34, 35, 36, 37, 39, 42, 45, 47, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [6, 81, 72], ⟨28, true, (165349/500000)⟩⟩, ⟨.polynomial 35, [4, 29, 65], ⟨39, true, (16213/40000)⟩⟩, ⟨.polynomial 36, [87, 86, 14], ⟨45, true, (315497/1000000)⟩⟩, ⟨.polynomial 37, [87, 27, 14], ⟨58, true, (198149/500000)⟩⟩, ⟨.polynomial 38, [6, 32, 59], ⟨69, true, (39391/125000)⟩⟩, ⟨.polynomial 70, [32, 77, 25], ⟨258, true, (329913/1000000)⟩⟩, ⟨.polynomial 39, [13, 78, 32], ⟨128, true, (216419/500000)⟩⟩, ⟨.polynomial 71, [79, 32, 26], ⟨289, true, (424683/1000000)⟩⟩]
def state17 : List Endpoint := [⟨289, true, (424683/1000000)⟩, ⟨128, true, (216419/500000)⟩, ⟨258, true, (329913/1000000)⟩, ⟨69, true, (39391/125000)⟩, ⟨58, true, (198149/500000)⟩, ⟨45, true, (315497/1000000)⟩, ⟨39, true, (16213/40000)⟩, ⟨28, true, (165349/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 40, [78, 75, 25], ⟨347, true, (162019/500000)⟩⟩, ⟨.polynomial 41, [79, 74, 25], ⟨349, true, (38221/100000)⟩⟩, ⟨.polynomial 42, [18, 76, 36], ⟨138, true, (336463/1000000)⟩⟩, ⟨.polynomial 43, [16, 75, 24], ⟨139, true, (4271/12500)⟩⟩, ⟨.polynomial 44, [79, 78, 26], ⟨378, true, (70763/250000)⟩⟩, ⟨.polynomial 45, [79, 78, 32], ⟨389, true, (310957/1000000)⟩⟩, ⟨.polynomial 46, [74, 23, 70], ⟨148, true, (325829/1000000)⟩⟩, ⟨.polynomial 47, [73, 26, 71], ⟨158, true, (168377/500000)⟩⟩]
def state18 : List Endpoint := [⟨158, true, (168377/500000)⟩, ⟨148, true, (325829/1000000)⟩, ⟨389, true, (310957/1000000)⟩, ⟨378, true, (70763/250000)⟩, ⟨139, true, (4271/12500)⟩, ⟨138, true, (336463/1000000)⟩, ⟨349, true, (38221/100000)⟩, ⟨347, true, (162019/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 48, [31, 29, 71], ⟨169, true, (312949/1000000)⟩⟩, ⟨.polynomial 50, [88, 84, 87, 22, 48], ⟨136, true, (4711/40000)⟩⟩, ⟨.polynomial 51, [80, 47, 79, 3, 53], ⟨489, true, (135813/1000000)⟩⟩, ⟨.polynomial 52, [16, 76, 56, 80, 54], ⟨59, true, (63177/500000)⟩⟩, ⟨.polynomial 53, [82, 77, 81, 4, 55], ⟨589, true, (130611/1000000)⟩⟩, ⟨.polynomial 54, [109, 6, 107, 14, 70], ⟨18, true, (3447/20000)⟩⟩, ⟨.polynomial 8, [98, 78, 15, 82, 62], ⟨127, true, (119657/1000000)⟩⟩, ⟨.polynomial 9, [94, 80, 11, 86, 65], ⟨149, true, (60891/500000)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (60891/500000)⟩, ⟨127, true, (119657/1000000)⟩, ⟨18, true, (3447/20000)⟩, ⟨589, true, (130611/1000000)⟩, ⟨59, true, (63177/500000)⟩, ⟨489, true, (135813/1000000)⟩, ⟨136, true, (4711/40000)⟩, ⟨169, true, (312949/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 10, [95, 80, 13, 84, 64], ⟨137, true, (12727/100000)⟩⟩, ⟨.polynomial 72, [21, 97, 106, 19, 79], ⟨568, true, (58991/500000)⟩⟩, ⟨.polynomial 73, [107, 18, 48, 98, 80], ⟨689, true, (126767/1000000)⟩⟩, ⟨.polynomial 55, [18, 7, 91, 24, 17, 111, 80], ⟨479, true, (60371/500000)⟩⟩, ⟨.polynomial 56, [15, 8, 14, 112, 92, 24, 81], ⟨789, true, (115847/1000000)⟩⟩, ⟨.polynomial 57, [86, 114, 5, 113, 90, 112, 64], ⟨79, true, (93541/1000000)⟩⟩, ⟨.polynomial 59, [95, 29, 25, 108, 28, 102, 76], ⟨36, true, (111531/1000000)⟩⟩, ⟨.polynomial 61, [108, 13, 52, 67, 106, 99, 75], ⟨256, true, (15653/125000)⟩⟩]
def state20 : List Endpoint := [⟨256, true, (15653/125000)⟩, ⟨36, true, (111531/1000000)⟩, ⟨79, true, (93541/1000000)⟩, ⟨789, true, (115847/1000000)⟩, ⟨479, true, (60371/500000)⟩, ⟨689, true, (126767/1000000)⟩, ⟨568, true, (58991/500000)⟩, ⟨137, true, (12727/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [120, 91, 10, 107, 31, 50, 79], ⟨46, true, (85137/500000)⟩⟩, ⟨.polynomial 17, [113, 16, 109, 98, 69, 49, 77], ⟨269, true, (109471/500000)⟩⟩, ⟨.polynomial 18, [57, 90, 120, 21, 64, 43, 78], ⟨78, true, (38577/250000)⟩⟩, ⟨.polynomial 65, [4, 2, 105], ⟨34, true, (74961/200000)⟩⟩, ⟨.polynomial 66, [5, 117, 102], ⟨38, true, (297531/1000000)⟩⟩, ⟨.polynomial 20, [122, 7, 9], ⟨49, true, (307283/1000000)⟩⟩, ⟨.polynomial 21, [122, 3, 49], ⟨58, true, (199031/500000)⟩⟩, ⟨.polynomial 74, [41, 9, 94], ⟨69, true, (315353/1000000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (315353/1000000)⟩, ⟨58, true, (199031/500000)⟩, ⟨49, true, (307283/1000000)⟩, ⟨38, true, (297531/1000000)⟩, ⟨34, true, (74961/200000)⟩, ⟨78, true, (38577/250000)⟩, ⟨269, true, (109471/500000)⟩, ⟨46, true, (85137/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨69, true, (315353/1000000)⟩, ⟨58, true, (199031/500000)⟩, ⟨49, true, (307283/1000000)⟩, ⟨38, true, (297531/1000000)⟩, ⟨34, true, (74961/200000)⟩, ⟨78, true, (38577/250000)⟩, ⟨269, true, (109471/500000)⟩, ⟨256, true, (15653/125000)⟩, ⟨36, true, (111531/1000000)⟩, ⟨79, true, (93541/1000000)⟩, ⟨789, true, (115847/1000000)⟩, ⟨479, true, (60371/500000)⟩, ⟨689, true, (126767/1000000)⟩, ⟨568, true, (58991/500000)⟩, ⟨137, true, (12727/100000)⟩, ⟨149, true, (60891/500000)⟩, ⟨127, true, (119657/1000000)⟩, ⟨589, true, (130611/1000000)⟩, ⟨489, true, (135813/1000000)⟩, ⟨136, true, (4711/40000)⟩, ⟨169, true, (312949/1000000)⟩, ⟨148, true, (325829/1000000)⟩, ⟨349, true, (38221/100000)⟩, ⟨347, true, (162019/500000)⟩, ⟨45, true, (315497/1000000)⟩, ⟨28, true, (165349/500000)⟩, ⟨25, true, (330179/1000000)⟩, ⟨29, true, (102469/1000000)⟩, ⟨67, true, (32203/250000)⟩, ⟨37, true, (219009/1000000)⟩, ⟨27, true, (144179/1000000)⟩, ⟨26, true, (72349/500000)⟩, ⟨478, true, (139829/1000000)⟩, ⟨567, true, (27329/250000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨269, false, (57659/100000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (401/4000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 30, 31, 37, 39, 40, 41, 42, 43, 44, 46, 49, 50, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [5, 9, 10], ⟨89, true, (22731/62500)⟩⟩, ⟨.polynomial 67, [8, 78, 14], ⟨258, true, (168103/500000)⟩⟩, ⟨.polynomial 23, [79, 8, 14], ⟨289, true, (438709/1000000)⟩⟩, ⟨.polynomial 26, [22, 74, 37], ⟨138, true, (67317/200000)⟩⟩, ⟨.polynomial 68, [24, 41], ⟨129, true, (68281/500000)⟩⟩, ⟨.polynomial 29, [28, 55], ⟨357, true, (177053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [65, 83, 92, 37, 33, 57], ⟨269, false, (143763/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 84, 93, 38, 31, 89, 74], ⟨456, true, (142253/1000000)⟩⟩]
def state22 : List Endpoint := [⟨456, true, (142253/1000000)⟩, ⟨269, false, (143763/250000)⟩, ⟨357, true, (177053/1000000)⟩, ⟨129, true, (68281/500000)⟩, ⟨138, true, (67317/200000)⟩, ⟨289, true, (438709/1000000)⟩, ⟨258, true, (168103/500000)⟩, ⟨89, true, (22731/62500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [67, 85, 94, 39, 9, 6], ⟨568, true, (119291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [68, 86, 95, 40, 8, 6], ⟨689, true, (3259/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [68, 4, 99, 39, 67, 56], ⟨378, false, (477859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 82, 97, 19, 102, 87, 32], ⟨146, true, (14279/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [69, 83, 98, 20, 102, 35, 44], ⟨467, true, (14053/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [70, 84, 99, 21, 15, 35, 31], ⟨469, true, (25621/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [71, 85, 100, 22, 102, 28, 75], ⟨167, true, (98671/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [71, 26, 24, 105, 101, 79, 5], ⟨678, true, (12151/125000)⟩⟩]
def state23 : List Endpoint := [⟨678, true, (12151/125000)⟩, ⟨167, true, (98671/1000000)⟩, ⟨469, true, (25621/125000)⟩, ⟨467, true, (14053/100000)⟩, ⟨146, true, (14279/40000)⟩, ⟨378, false, (477859/1000000)⟩, ⟨689, true, (3259/25000)⟩, ⟨568, true, (119291/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [55, 49, 44, 105, 103, 78, 36], ⟨179, true, (7629/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [55, 77, 26, 45, 41, 9, 83], ⟨457, true, (130317/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [56, 78, 27, 46, 19, 9, 35], ⟨578, true, (159683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 94, 99, 103, 97, 13, 1], ⟨567, true, (55051/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [73, 83, 36, 98, 99, 87, 41], ⟨478, true, (140137/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [57, 8, 93, 96, 56, 112, 109], ⟨16, true, (67361/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [70, 8, 92, 97, 63, 103, 17], ⟨126, true, (216921/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 7, 94, 95, 117, 53, 48], ⟨26, true, (7461/50000)⟩⟩]
def state24 : List Endpoint := [⟨26, true, (7461/50000)⟩, ⟨126, true, (216921/1000000)⟩, ⟨16, true, (67361/500000)⟩, ⟨478, true, (140137/1000000)⟩, ⟨567, true, (55051/500000)⟩, ⟨578, true, (159683/1000000)⟩, ⟨457, true, (130317/1000000)⟩, ⟨179, true, (7629/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [69, 85, 3, 89, 100, 20], ⟨137, true, (25457/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [69, 86, 6, 88, 51, 118, 50], ⟨27, true, (29299/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [70, 87, 7, 89, 118, 61, 29], ⟨37, true, (219739/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [70, 37, 10, 88, 5, 113, 27], ⟨67, true, (64987/500000)⟩⟩, ⟨.polynomial 69, [53, 79], ⟨29, true, (10609/100000)⟩⟩, ⟨.polynomial 33, [3, 118, 107], ⟨25, true, (66499/200000)⟩⟩, ⟨.polynomial 34, [6, 116, 107], ⟨28, true, (16761/50000)⟩⟩, ⟨.polynomial 35, [4, 40, 100], ⟨39, true, (10157/25000)⟩⟩]
def state25 : List Endpoint := [⟨39, true, (10157/25000)⟩, ⟨28, true, (16761/50000)⟩, ⟨25, true, (66499/200000)⟩, ⟨29, true, (10609/100000)⟩, ⟨67, true, (64987/500000)⟩, ⟨37, true, (219739/1000000)⟩, ⟨27, true, (29299/200000)⟩, ⟨137, true, (25457/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨39, true, (10157/25000)⟩, ⟨28, true, (16761/50000)⟩, ⟨25, true, (66499/200000)⟩, ⟨29, true, (10609/100000)⟩, ⟨67, true, (64987/500000)⟩, ⟨37, true, (219739/1000000)⟩, ⟨27, true, (29299/200000)⟩, ⟨137, true, (25457/200000)⟩, ⟨26, true, (7461/50000)⟩, ⟨126, true, (216921/1000000)⟩, ⟨478, true, (140137/1000000)⟩, ⟨567, true, (55051/500000)⟩, ⟨578, true, (159683/1000000)⟩, ⟨457, true, (130317/1000000)⟩, ⟨179, true, (7629/62500)⟩, ⟨678, true, (12151/125000)⟩, ⟨167, true, (98671/1000000)⟩, ⟨469, true, (25621/125000)⟩, ⟨467, true, (14053/100000)⟩, ⟨146, true, (14279/40000)⟩, ⟨689, true, (3259/25000)⟩, ⟨568, true, (119291/1000000)⟩, ⟨456, true, (142253/1000000)⟩, ⟨269, false, (143763/250000)⟩, ⟨89, true, (22731/62500)⟩, ⟨34, true, (74961/200000)⟩, ⟨78, true, (38577/250000)⟩, ⟨269, true, (109471/500000)⟩, ⟨256, true, (15653/125000)⟩, ⟨79, true, (93541/1000000)⟩, ⟨149, true, (60891/500000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (401/4000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 31, 36, 37, 38, 39, 41, 47, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 36, [83, 82, 13], ⟨45, true, (316317/1000000)⟩⟩, ⟨.polynomial 37, [83, 27, 13], ⟨58, true, (406991/1000000)⟩⟩, ⟨.polynomial 38, [6, 31, 56], ⟨69, true, (63303/200000)⟩⟩, ⟨.polynomial 70, [31, 74, 24], ⟨258, true, (67503/200000)⟩⟩, ⟨.polynomial 39, [13, 75, 35], ⟨128, true, (435731/1000000)⟩⟩, ⟨.polynomial 71, [76, 32, 25], ⟨289, true, (221151/500000)⟩⟩, ⟨.polynomial 40, [75, 72, 24], ⟨347, true, (32653/100000)⟩⟩, ⟨.polynomial 41, [76, 71, 24], ⟨349, true, (48871/125000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (48871/125000)⟩, ⟨347, true, (32653/100000)⟩, ⟨289, true, (221151/500000)⟩, ⟨128, true, (435731/1000000)⟩, ⟨258, true, (67503/200000)⟩, ⟨69, true, (63303/200000)⟩, ⟨58, true, (406991/1000000)⟩, ⟨45, true, (316317/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 43, [15, 71, 22], ⟨139, true, (342349/1000000)⟩⟩, ⟨.polynomial 44, [75, 74, 24], ⟨378, true, (35401/125000)⟩⟩, ⟨.polynomial 45, [75, 74, 30], ⟨389, true, (7909/25000)⟩⟩, ⟨.polynomial 46, [70, 21, 66], ⟨148, true, (326137/1000000)⟩⟩, ⟨.polynomial 47, [69, 24, 67], ⟨158, true, (345683/1000000)⟩⟩, ⟨.polynomial 48, [29, 27, 67], ⟨169, true, (62747/200000)⟩⟩, ⟨.polynomial 50, [84, 80, 83, 21, 47], ⟨136, true, (58889/500000)⟩⟩, ⟨.polynomial 51, [76, 45, 75, 3, 51], ⟨489, true, (34033/250000)⟩⟩]
def state27 : List Endpoint := [⟨489, true, (34033/250000)⟩, ⟨136, true, (58889/500000)⟩, ⟨169, true, (62747/200000)⟩, ⟨158, true, (345683/1000000)⟩, ⟨148, true, (326137/1000000)⟩, ⟨389, true, (7909/25000)⟩, ⟨378, true, (35401/125000)⟩, ⟨139, true, (342349/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [15, 72, 54, 76, 52], ⟨59, true, (126603/1000000)⟩⟩, ⟨.polynomial 53, [78, 73, 77, 4, 53], ⟨589, true, (5333/40000)⟩⟩, ⟨.polynomial 54, [104, 6, 102, 13, 66], ⟨18, true, (173303/1000000)⟩⟩, ⟨.polynomial 9, [89, 75, 10, 81, 61], ⟨149, true, (30469/250000)⟩⟩, ⟨.polynomial 72, [18, 91, 99, 16, 73], ⟨568, true, (60477/500000)⟩⟩, ⟨.polynomial 73, [100, 15, 45, 92, 74], ⟨689, true, (2046/15625)⟩⟩, ⟨.polynomial 55, [15, 5, 85, 21, 14, 104, 74], ⟨479, true, (12221/100000)⟩⟩, ⟨.polynomial 56, [13, 6, 12, 105, 86, 21, 75], ⟨789, true, (58829/500000)⟩⟩]
def state28 : List Endpoint := [⟨789, true, (58829/500000)⟩, ⟨479, true, (12221/100000)⟩, ⟨689, true, (2046/15625)⟩, ⟨568, true, (60477/500000)⟩, ⟨149, true, (30469/250000)⟩, ⟨18, true, (173303/1000000)⟩, ⟨589, true, (5333/40000)⟩, ⟨59, true, (126603/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [80, 107, 4, 106, 84, 105, 60], ⟨79, true, (9357/100000)⟩⟩, ⟨.polynomial 59, [89, 26, 22, 101, 25, 96, 71], ⟨36, true, (5613/50000)⟩⟩, ⟨.polynomial 61, [101, 11, 48, 63, 99, 93, 70], ⟨256, true, (62743/500000)⟩⟩, ⟨.polynomial 62, [113, 85, 8, 100, 28, 46, 74], ⟨46, true, (86363/500000)⟩⟩, ⟨.polynomial 17, [106, 14, 102, 92, 65, 45, 72], ⟨269, true, (11099/50000)⟩⟩, ⟨.polynomial 18, [54, 84, 113, 19, 61, 39, 73], ⟨78, true, (155889/1000000)⟩⟩, ⟨.polynomial 65, [4, 2, 99], ⟨34, true, (188993/500000)⟩⟩, ⟨.polynomial 66, [5, 110, 96], ⟨38, true, (14913/50000)⟩⟩]
def state29 : List Endpoint := [⟨38, true, (14913/50000)⟩, ⟨34, true, (188993/500000)⟩, ⟨78, true, (155889/1000000)⟩, ⟨269, true, (11099/50000)⟩, ⟨46, true, (86363/500000)⟩, ⟨256, true, (62743/500000)⟩, ⟨36, true, (5613/50000)⟩, ⟨79, true, (9357/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 20, [115, 7, 9], ⟨49, true, (15439/50000)⟩⟩, ⟨.polynomial 21, [115, 3, 45], ⟨58, true, (102143/250000)⟩⟩, ⟨.polynomial 74, [38, 9, 88], ⟨69, true, (4946/15625)⟩⟩, ⟨.polynomial 22, [5, 10, 11], ⟨89, true, (367117/1000000)⟩⟩, ⟨.polynomial 67, [9, 107, 15], ⟨258, true, (4243/12500)⟩⟩, ⟨.polynomial 23, [108, 8, 15], ⟨289, true, (111481/250000)⟩⟩, ⟨.polynomial 68, [24, 61], ⟨129, true, (137377/1000000)⟩⟩, ⟨.polynomial 29, [32, 84], ⟨357, true, (35683/200000)⟩⟩]
def state30 : List Endpoint := [⟨357, true, (35683/200000)⟩, ⟨129, true, (137377/1000000)⟩, ⟨289, true, (111481/250000)⟩, ⟨258, true, (4243/12500)⟩, ⟨89, true, (367117/1000000)⟩, ⟨69, true, (4946/15625)⟩, ⟨58, true, (102143/250000)⟩, ⟨49, true, (15439/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨357, true, (35683/200000)⟩, ⟨129, true, (137377/1000000)⟩, ⟨289, true, (111481/250000)⟩, ⟨258, true, (4243/12500)⟩, ⟨89, true, (367117/1000000)⟩, ⟨69, true, (4946/15625)⟩, ⟨58, true, (102143/250000)⟩, ⟨49, true, (15439/50000)⟩, ⟨38, true, (14913/50000)⟩, ⟨34, true, (188993/500000)⟩, ⟨78, true, (155889/1000000)⟩, ⟨269, true, (11099/50000)⟩, ⟨256, true, (62743/500000)⟩, ⟨36, true, (5613/50000)⟩, ⟨79, true, (9357/100000)⟩, ⟨789, true, (58829/500000)⟩, ⟨479, true, (12221/100000)⟩, ⟨149, true, (30469/250000)⟩, ⟨589, true, (5333/40000)⟩, ⟨489, true, (34033/250000)⟩, ⟨136, true, (58889/500000)⟩, ⟨169, true, (62747/200000)⟩, ⟨148, true, (326137/1000000)⟩, ⟨349, true, (48871/125000)⟩, ⟨347, true, (32653/100000)⟩, ⟨45, true, (316317/1000000)⟩, ⟨28, true, (16761/50000)⟩, ⟨25, true, (66499/200000)⟩, ⟨29, true, (10609/100000)⟩, ⟨67, true, (64987/500000)⟩, ⟨37, true, (219739/1000000)⟩, ⟨27, true, (29299/200000)⟩, ⟨137, true, (25457/200000)⟩, ⟨26, true, (7461/50000)⟩, ⟨478, true, (140137/1000000)⟩, ⟨567, true, (55051/500000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (401/4000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 22, 24, 25, 26, 28, 32, 33, 39, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [58, 76, 84, 33, 28, 51], ⟨269, false, (574463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [59, 77, 85, 34, 26, 81, 67], ⟨456, true, (71193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [60, 78, 86, 35, 8, 5], ⟨568, true, (30381/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [61, 79, 87, 36, 7, 5], ⟨689, true, (16511/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [61, 4, 91, 34, 60, 50], ⟨378, false, (477777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [61, 75, 89, 18, 94, 80, 27], ⟨146, true, (357097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 76, 90, 19, 94, 30, 40], ⟨467, true, (28213/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [63, 77, 91, 20, 14, 30, 26], ⟨469, true, (206879/1000000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (206879/1000000)⟩, ⟨467, true, (28213/200000)⟩, ⟨146, true, (357097/1000000)⟩, ⟨378, false, (477777/1000000)⟩, ⟨689, true, (16511/125000)⟩, ⟨568, true, (30381/250000)⟩, ⟨456, true, (71193/500000)⟩, ⟨269, false, (574463/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 78, 92, 21, 94, 40, 68], ⟨167, true, (49337/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [64, 25, 23, 97, 93, 72, 5], ⟨678, true, (97403/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [50, 45, 39, 97, 95, 71, 31], ⟨179, true, (122167/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [50, 70, 25, 40, 36, 9, 76], ⟨457, true, (2609/20000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [51, 71, 26, 41, 18, 9, 30], ⟨578, true, (163163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 87, 91, 95, 90, 13, 1], ⟨567, true, (110313/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [52, 7, 85, 88, 51, 103, 100], ⟨16, true, (6739/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [63, 7, 84, 89, 57, 94, 16], ⟨126, true, (21777/100000)⟩⟩]
def state32 : List Endpoint := [⟨126, true, (21777/100000)⟩, ⟨16, true, (6739/50000)⟩, ⟨567, true, (110313/1000000)⟩, ⟨578, true, (163163/1000000)⟩, ⟨457, true, (2609/20000)⟩, ⟨179, true, (122167/1000000)⟩, ⟨678, true, (97403/1000000)⟩, ⟨167, true, (49337/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [63, 78, 48, 16, 89, 82, 38], ⟨478, true, (17557/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 7, 87, 88, 109, 48, 43], ⟨26, true, (150561/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [63, 78, 5, 80, 45, 109, 44], ⟨27, true, (73633/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [64, 79, 6, 81, 109, 56, 27], ⟨37, true, (219821/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [64, 35, 9, 80, 5, 104, 25], ⟨67, true, (65127/500000)⟩⟩, ⟨.polynomial 69, [47, 72], ⟨29, true, (107541/1000000)⟩⟩, ⟨.polynomial 33, [3, 109, 99], ⟨25, true, (166633/500000)⟩⟩, ⟨.polynomial 34, [5, 107, 99], ⟨28, true, (336561/1000000)⟩⟩]
def state33 : List Endpoint := [⟨28, true, (336561/1000000)⟩, ⟨25, true, (166633/500000)⟩, ⟨29, true, (107541/1000000)⟩, ⟨67, true, (65127/500000)⟩, ⟨37, true, (219821/1000000)⟩, ⟨27, true, (73633/500000)⟩, ⟨26, true, (150561/1000000)⟩, ⟨478, true, (17557/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [4, 38, 92], ⟨39, true, (406391/1000000)⟩⟩, ⟨.polynomial 36, [113, 112, 13], ⟨45, true, (6329/20000)⟩⟩, ⟨.polynomial 37, [113, 36, 13], ⟨58, true, (103013/250000)⟩⟩, ⟨.polynomial 38, [6, 41, 86], ⟨69, true, (39603/125000)⟩⟩, ⟨.polynomial 70, [40, 104, 25], ⟨258, true, (34001/100000)⟩⟩, ⟨.polynomial 39, [13, 105, 65], ⟨128, true, (21829/50000)⟩⟩, ⟨.polynomial 71, [106, 41, 26], ⟨289, true, (111767/250000)⟩⟩, ⟨.polynomial 40, [105, 102, 24], ⟨347, true, (65413/200000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (65413/200000)⟩, ⟨289, true, (111767/250000)⟩, ⟨128, true, (21829/50000)⟩, ⟨258, true, (34001/100000)⟩, ⟨69, true, (39603/125000)⟩, ⟨58, true, (103013/250000)⟩, ⟨45, true, (6329/20000)⟩, ⟨39, true, (406391/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨347, true, (65413/200000)⟩, ⟨289, true, (111767/250000)⟩, ⟨128, true, (21829/50000)⟩, ⟨258, true, (34001/100000)⟩, ⟨69, true, (39603/125000)⟩, ⟨58, true, (103013/250000)⟩, ⟨45, true, (6329/20000)⟩, ⟨39, true, (406391/1000000)⟩, ⟨28, true, (336561/1000000)⟩, ⟨25, true, (166633/500000)⟩, ⟨29, true, (107541/1000000)⟩, ⟨67, true, (65127/500000)⟩, ⟨37, true, (219821/1000000)⟩, ⟨27, true, (73633/500000)⟩, ⟨26, true, (150561/1000000)⟩, ⟨478, true, (17557/125000)⟩, ⟨567, true, (110313/1000000)⟩, ⟨578, true, (163163/1000000)⟩, ⟨179, true, (122167/1000000)⟩, ⟨678, true, (97403/1000000)⟩, ⟨167, true, (49337/500000)⟩, ⟨469, true, (206879/1000000)⟩, ⟨146, true, (357097/1000000)⟩, ⟨689, true, (16511/125000)⟩, ⟨456, true, (71193/500000)⟩, ⟨269, false, (574463/1000000)⟩, ⟨89, true, (367117/1000000)⟩, ⟨34, true, (188993/500000)⟩, ⟨149, true, (30469/250000)⟩, ⟨136, true, (58889/500000)⟩, ⟨137, true, (25457/200000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (401/4000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 26, 28, 30, 31, 36, 41, 49, 52, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 41, [69, 64, 21], ⟨349, true, (392879/1000000)⟩⟩, ⟨.polynomial 43, [31, 64, 19], ⟨139, true, (85613/250000)⟩⟩, ⟨.polynomial 44, [68, 67, 21], ⟨378, true, (283403/1000000)⟩⟩, ⟨.polynomial 45, [68, 67, 26], ⟨389, true, (39761/125000)⟩⟩, ⟨.polynomial 46, [63, 19, 59], ⟨148, true, (40807/125000)⟩⟩, ⟨.polynomial 47, [62, 22, 60], ⟨158, true, (349163/1000000)⟩⟩, ⟨.polynomial 48, [26, 24, 60], ⟨169, true, (313841/1000000)⟩⟩, ⟨.polynomial 51, [68, 35, 67, 2, 43], ⟨489, true, (136257/1000000)⟩⟩]
def state35 : List Endpoint := [⟨489, true, (136257/1000000)⟩, ⟨169, true, (313841/1000000)⟩, ⟨158, true, (349163/1000000)⟩, ⟨148, true, (40807/125000)⟩, ⟨389, true, (39761/125000)⟩, ⟨378, true, (283403/1000000)⟩, ⟨139, true, (85613/250000)⟩, ⟨349, true, (392879/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 52, [14, 64, 46, 68, 44], ⟨59, true, (31661/250000)⟩⟩, ⟨.polynomial 53, [70, 65, 69, 3, 45], ⟨589, true, (67191/500000)⟩⟩, ⟨.polynomial 54, [96, 5, 94, 12, 58], ⟨18, true, (173607/1000000)⟩⟩, ⟨.polynomial 9, [81, 67, 9, 73, 53], ⟨149, true, (121891/1000000)⟩⟩, ⟨.polynomial 72, [17, 83, 91, 15, 65], ⟨568, true, (61091/500000)⟩⟩, ⟨.polynomial 73, [92, 14, 39, 84, 66], ⟨689, true, (66137/500000)⟩⟩, ⟨.polynomial 55, [14, 5, 77, 20, 13, 96, 66], ⟨479, true, (3063/25000)⟩⟩, ⟨.polynomial 56, [12, 6, 11, 97, 78, 20, 67], ⟨789, true, (118419/1000000)⟩⟩]
def state36 : List Endpoint := [⟨789, true, (118419/1000000)⟩, ⟨479, true, (3063/25000)⟩, ⟨689, true, (66137/500000)⟩, ⟨568, true, (61091/500000)⟩, ⟨149, true, (121891/1000000)⟩, ⟨18, true, (173607/1000000)⟩, ⟨589, true, (67191/500000)⟩, ⟨59, true, (31661/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 57, [72, 99, 4, 98, 76, 97, 52], ⟨79, true, (46787/500000)⟩⟩, ⟨.polynomial 59, [81, 25, 21, 93, 24, 88, 63], ⟨36, true, (112447/1000000)⟩⟩, ⟨.polynomial 61, [93, 47, 42, 55, 91, 85, 62], ⟨256, true, (15691/125000)⟩⟩, ⟨.polynomial 62, [105, 77, 8, 92, 27, 41, 66], ⟨46, true, (173381/1000000)⟩⟩, ⟨.polynomial 17, [98, 13, 94, 84, 57, 41, 64], ⟨269, true, (111311/500000)⟩⟩, ⟨.polynomial 18, [48, 76, 105, 18, 53, 36, 65], ⟨78, true, (39087/250000)⟩⟩, ⟨.polynomial 65, [4, 2, 91], ⟨34, true, (94707/250000)⟩⟩, ⟨.polynomial 66, [5, 102, 88], ⟨38, true, (298447/1000000)⟩⟩]
def state37 : List Endpoint := [⟨38, true, (298447/1000000)⟩, ⟨34, true, (94707/250000)⟩, ⟨78, true, (39087/250000)⟩, ⟨269, true, (111311/500000)⟩, ⟨46, true, (173381/1000000)⟩, ⟨256, true, (15691/125000)⟩, ⟨36, true, (112447/1000000)⟩, ⟨79, true, (46787/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 20, [107, 7, 9], ⟨49, true, (154547/500000)⟩⟩, ⟨.polynomial 21, [107, 3, 42], ⟨58, true, (412511/1000000)⟩⟩, ⟨.polynomial 74, [37, 9, 80], ⟨69, true, (79207/250000)⟩⟩, ⟨.polynomial 22, [5, 10, 11], ⟨89, true, (368341/1000000)⟩⟩, ⟨.polynomial 67, [9, 99, 15], ⟨258, true, (34071/100000)⟩⟩, ⟨.polynomial 23, [100, 8, 15], ⟨289, true, (55987/125000)⟩⟩, ⟨.polynomial 68, [23, 55], ⟨129, true, (34401/250000)⟩⟩, ⟨.polynomial 29, [31, 76], ⟨357, true, (178707/1000000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (178707/1000000)⟩, ⟨129, true, (34401/250000)⟩, ⟨289, true, (55987/125000)⟩, ⟨258, true, (34071/100000)⟩, ⟨89, true, (368341/1000000)⟩, ⟨69, true, (79207/250000)⟩, ⟨58, true, (412511/1000000)⟩, ⟨49, true, (154547/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [85, 103, 111, 46, 42, 78], ⟨269, false, (143557/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [86, 104, 112, 47, 39, 108, 94], ⟨456, true, (17801/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [87, 105, 113, 48, 8, 5], ⟨568, true, (12237/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [88, 106, 114, 49, 7, 5], ⟨689, true, (2072/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [88, 4, 118, 48, 87, 77], ⟨378, false, (59721/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [88, 102, 116, 19, 121, 107, 32], ⟨146, true, (357177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [89, 103, 117, 20, 121, 38, 53], ⟨467, true, (141233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [90, 104, 118, 21, 14, 38, 31], ⟨469, true, (207331/1000000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (207331/1000000)⟩, ⟨467, true, (141233/1000000)⟩, ⟨146, true, (357177/1000000)⟩, ⟨378, false, (59721/125000)⟩, ⟨689, true, (2072/15625)⟩, ⟨568, true, (12237/100000)⟩, ⟨456, true, (17801/125000)⟩, ⟨269, false, (143557/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨469, true, (207331/1000000)⟩, ⟨467, true, (141233/1000000)⟩, ⟨146, true, (357177/1000000)⟩, ⟨378, false, (59721/125000)⟩, ⟨689, true, (2072/15625)⟩, ⟨568, true, (12237/100000)⟩, ⟨456, true, (17801/125000)⟩, ⟨269, false, (143557/250000)⟩, ⟨357, true, (178707/1000000)⟩, ⟨129, true, (34401/250000)⟩, ⟨89, true, (368341/1000000)⟩, ⟨69, true, (79207/250000)⟩, ⟨58, true, (412511/1000000)⟩, ⟨38, true, (298447/1000000)⟩, ⟨34, true, (94707/250000)⟩, ⟨78, true, (39087/250000)⟩, ⟨269, true, (111311/500000)⟩, ⟨256, true, (15691/125000)⟩, ⟨79, true, (46787/500000)⟩, ⟨789, true, (118419/1000000)⟩, ⟨479, true, (3063/25000)⟩, ⟨149, true, (121891/1000000)⟩, ⟨589, true, (67191/500000)⟩, ⟨169, true, (313841/1000000)⟩, ⟨148, true, (40807/125000)⟩, ⟨45, true, (6329/20000)⟩, ⟨28, true, (336561/1000000)⟩, ⟨25, true, (166633/500000)⟩, ⟨67, true, (65127/500000)⟩, ⟨27, true, (73633/500000)⟩, ⟨567, true, (110313/1000000)⟩, ⟨167, true, (49337/500000)⟩, ⟨136, true, (58889/500000)⟩, ⟨137, true, (25457/200000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (401/4000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 25, 28, 30, 33, 35, 46, 48, 49, 51, 53, 56, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [53, 20, 18, 86, 82, 61, 4], ⟨678, true, (97461/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [39, 31, 29, 86, 84, 60, 24], ⟨179, true, (122181/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [39, 59, 20, 30, 27, 8, 65], ⟨457, true, (130471/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [40, 60, 21, 31, 15, 8, 25], ⟨578, true, (82239/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 76, 80, 84, 79, 12, 1], ⟨567, true, (110357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [41, 6, 74, 77, 40, 92, 89], ⟨16, true, (67399/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [52, 6, 73, 78, 46, 83, 15], ⟨126, true, (27249/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [52, 67, 40, 15, 78, 71, 31], ⟨478, true, (70299/500000)⟩⟩]
def state40 : List Endpoint := [⟨478, true, (70299/500000)⟩, ⟨126, true, (27249/125000)⟩, ⟨16, true, (67399/500000)⟩, ⟨567, true, (110357/1000000)⟩, ⟨578, true, (82239/500000)⟩, ⟨457, true, (130471/1000000)⟩, ⟨179, true, (122181/1000000)⟩, ⟨678, true, (97461/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [11, 7, 76, 77, 98, 37, 34], ⟨26, true, (150973/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [52, 67, 5, 69, 36, 98, 35], ⟨27, true, (9219/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [53, 68, 6, 70, 98, 45, 23], ⟨37, true, (109921/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [53, 30, 9, 69, 5, 93, 22], ⟨67, true, (130341/1000000)⟩⟩, ⟨.polynomial 69, [38, 61], ⟨29, true, (107971/1000000)⟩⟩, ⟨.polynomial 33, [3, 98, 88], ⟨25, true, (5211/15625)⟩⟩, ⟨.polynomial 34, [5, 96, 88], ⟨28, true, (336973/1000000)⟩⟩, ⟨.polynomial 35, [4, 33, 81], ⟨39, true, (25401/62500)⟩⟩]
def state41 : List Endpoint := [⟨39, true, (25401/62500)⟩, ⟨28, true, (336973/1000000)⟩, ⟨25, true, (5211/15625)⟩, ⟨29, true, (107971/1000000)⟩, ⟨67, true, (130341/1000000)⟩, ⟨37, true, (109921/500000)⟩, ⟨27, true, (9219/62500)⟩, ⟨26, true, (150973/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 36, [102, 101, 13], ⟨45, true, (316471/1000000)⟩⟩, ⟨.polynomial 37, [102, 32, 13], ⟨58, true, (206913/500000)⟩⟩, ⟨.polynomial 38, [6, 36, 75], ⟨69, true, (63383/200000)⟩⟩, ⟨.polynomial 70, [36, 93, 24], ⟨258, true, (170449/500000)⟩⟩, ⟨.polynomial 39, [13, 94, 54], ⟨128, true, (218401/500000)⟩⟩, ⟨.polynomial 71, [95, 37, 25], ⟨289, true, (44823/100000)⟩⟩, ⟨.polynomial 40, [94, 91, 23], ⟨347, true, (327233/1000000)⟩⟩, ⟨.polynomial 41, [95, 90, 23], ⟨349, true, (393331/1000000)⟩⟩]
def state42 : List Endpoint := [⟨349, true, (393331/1000000)⟩, ⟨347, true, (327233/1000000)⟩, ⟨289, true, (44823/100000)⟩, ⟨128, true, (218401/500000)⟩, ⟨258, true, (170449/500000)⟩, ⟨69, true, (63383/200000)⟩, ⟨58, true, (206913/500000)⟩, ⟨45, true, (316471/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 43, [57, 90, 22], ⟨139, true, (171233/500000)⟩⟩, ⟨.polynomial 44, [94, 93, 24], ⟨378, true, (283461/1000000)⟩⟩, ⟨.polynomial 45, [94, 93, 30], ⟨389, true, (19913/62500)⟩⟩, ⟨.polynomial 46, [89, 19, 85], ⟨148, true, (163299/500000)⟩⟩, ⟨.polynomial 47, [88, 24, 86], ⟨158, true, (175239/500000)⟩⟩, ⟨.polynomial 48, [60, 27, 86], ⟨169, true, (62771/200000)⟩⟩, ⟨.polynomial 51, [94, 51, 93, 2, 69], ⟨489, true, (27261/200000)⟩⟩, ⟨.polynomial 52, [14, 90, 72, 94, 70], ⟨59, true, (2533/20000)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (2533/20000)⟩, ⟨489, true, (27261/200000)⟩, ⟨169, true, (62771/200000)⟩, ⟨158, true, (175239/500000)⟩, ⟨148, true, (163299/500000)⟩, ⟨389, true, (19913/62500)⟩, ⟨378, true, (283461/1000000)⟩, ⟨139, true, (171233/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [96, 91, 95, 3, 71], ⟨589, true, (67391/500000)⟩⟩, ⟨.polynomial 54, [122, 5, 120, 12, 84], ⟨18, true, (173693/1000000)⟩⟩, ⟨.polynomial 9, [107, 93, 9, 99, 79], ⟨149, true, (121893/1000000)⟩⟩, ⟨.polynomial 72, [17, 109, 117, 15, 91], ⟨568, true, (61307/500000)⟩⟩, ⟨.polynomial 73, [118, 14, 46, 110, 92], ⟨689, true, (66331/500000)⟩⟩, ⟨.polynomial 55, [14, 5, 103, 20, 13, 122, 92], ⟨479, true, (122597/1000000)⟩⟩, ⟨.polynomial 56, [12, 6, 11, 123, 104, 20, 93], ⟨789, true, (118673/1000000)⟩⟩, ⟨.polynomial 57, [98, 125, 4, 124, 102, 123, 78], ⟨79, true, (3743/40000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (3743/40000)⟩, ⟨789, true, (118673/1000000)⟩, ⟨479, true, (122597/1000000)⟩, ⟨689, true, (66331/500000)⟩, ⟨568, true, (61307/500000)⟩, ⟨149, true, (121893/1000000)⟩, ⟨18, true, (173693/1000000)⟩, ⟨589, true, (67391/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨79, true, (3743/40000)⟩, ⟨789, true, (118673/1000000)⟩, ⟨479, true, (122597/1000000)⟩, ⟨689, true, (66331/500000)⟩, ⟨568, true, (61307/500000)⟩, ⟨149, true, (121893/1000000)⟩, ⟨18, true, (173693/1000000)⟩, ⟨589, true, (67391/500000)⟩, ⟨489, true, (27261/200000)⟩, ⟨169, true, (62771/200000)⟩, ⟨148, true, (163299/500000)⟩, ⟨378, true, (283461/1000000)⟩, ⟨349, true, (393331/1000000)⟩, ⟨347, true, (327233/1000000)⟩, ⟨69, true, (63383/200000)⟩, ⟨45, true, (316471/1000000)⟩, ⟨39, true, (25401/62500)⟩, ⟨28, true, (336973/1000000)⟩, ⟨25, true, (5211/15625)⟩, ⟨29, true, (107971/1000000)⟩, ⟨67, true, (130341/1000000)⟩, ⟨37, true, (109921/500000)⟩, ⟨27, true, (9219/62500)⟩, ⟨26, true, (150973/1000000)⟩, ⟨478, true, (70299/500000)⟩, ⟨567, true, (110357/1000000)⟩, ⟨578, true, (82239/500000)⟩, ⟨469, true, (207331/1000000)⟩, ⟨146, true, (357177/1000000)⟩, ⟨456, true, (17801/125000)⟩, ⟨269, false, (143557/250000)⟩, ⟨34, true, (94707/250000)⟩, ⟨167, true, (49337/500000)⟩, ⟨136, true, (58889/500000)⟩, ⟨137, true, (25457/200000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (401/4000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 16, 17, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 40, 42, 46, 47, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 59, [67, 17, 14, 79, 16, 74, 50], ⟨36, true, (112503/1000000)⟩⟩, ⟨.polynomial 61, [79, 34, 30, 42, 77, 71, 49], ⟨256, true, (25107/200000)⟩⟩, ⟨.polynomial 62, [91, 64, 8, 78, 19, 30, 53], ⟨46, true, (173599/1000000)⟩⟩, ⟨.polynomial 17, [84, 12, 80, 70, 44, 30, 51], ⟨269, true, (22277/100000)⟩⟩, ⟨.polynomial 18, [35, 63, 91, 15, 40, 28, 52], ⟨78, true, (78241/500000)⟩⟩, ⟨.polynomial 65, [4, 2, 77], ⟨34, true, (189551/500000)⟩⟩, ⟨.polynomial 66, [5, 88, 74], ⟨38, true, (298503/1000000)⟩⟩, ⟨.polynomial 20, [93, 7, 9], ⟨49, true, (77293/250000)⟩⟩]
def state45 : List Endpoint := [⟨49, true, (77293/250000)⟩, ⟨38, true, (298503/1000000)⟩, ⟨34, true, (189551/500000)⟩, ⟨78, true, (78241/500000)⟩, ⟨269, true, (22277/100000)⟩, ⟨46, true, (173599/1000000)⟩, ⟨256, true, (25107/200000)⟩, ⟨36, true, (112503/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 21, [93, 3, 34], ⟨58, true, (10349/25000)⟩⟩, ⟨.polynomial 74, [29, 9, 67], ⟨69, true, (79229/250000)⟩⟩, ⟨.polynomial 22, [5, 10, 11], ⟨89, true, (36873/100000)⟩⟩, ⟨.polynomial 67, [9, 85, 15], ⟨258, true, (341149/1000000)⟩⟩, ⟨.polynomial 23, [86, 8, 15], ⟨289, true, (28027/62500)⟩⟩, ⟨.polynomial 68, [22, 43], ⟨129, true, (68841/500000)⟩⟩, ⟨.polynomial 29, [27, 63], ⟨357, true, (178799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [72, 89, 97, 38, 34, 65], ⟨269, false, (287079/500000)⟩⟩]
def state46 : List Endpoint := [⟨269, false, (287079/500000)⟩, ⟨357, true, (178799/1000000)⟩, ⟨129, true, (68841/500000)⟩, ⟨289, true, (28027/62500)⟩, ⟨258, true, (341149/1000000)⟩, ⟨89, true, (36873/100000)⟩, ⟨69, true, (79229/250000)⟩, ⟨58, true, (10349/25000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 90, 98, 39, 31, 94, 81], ⟨456, true, (142411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [74, 91, 99, 40, 8, 5], ⟨568, true, (122677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [75, 92, 100, 41, 7, 5], ⟨689, true, (66379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [75, 4, 104, 40, 74, 64], ⟨378, false, (238883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [75, 88, 102, 19, 107, 93, 30], ⟨146, true, (35721/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [76, 89, 103, 20, 107, 34, 45], ⟨467, true, (70647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [77, 90, 104, 21, 14, 34, 30], ⟨469, true, (207451/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [77, 25, 23, 109, 105, 85, 4], ⟨678, true, (48739/500000)⟩⟩]
def state47 : List Endpoint := [⟨678, true, (48739/500000)⟩, ⟨469, true, (207451/1000000)⟩, ⟨467, true, (70647/500000)⟩, ⟨146, true, (35721/100000)⟩, ⟨378, false, (238883/500000)⟩, ⟨689, true, (66379/500000)⟩, ⟨568, true, (122677/1000000)⟩, ⟨456, true, (142411/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [63, 49, 44, 109, 107, 84, 33], ⟨179, true, (122183/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [63, 83, 25, 45, 40, 8, 89], ⟨457, true, (5219/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [64, 84, 26, 46, 17, 8, 33], ⟨578, true, (164961/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [80, 99, 103, 107, 102, 12, 1], ⟨567, true, (11037/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [65, 6, 97, 100, 64, 115, 112], ⟨16, true, (33701/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [76, 6, 96, 101, 70, 106, 15], ⟨126, true, (109031/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [76, 91, 64, 15, 101, 95, 40], ⟨478, true, (35163/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [11, 7, 99, 100, 121, 53, 48], ⟨26, true, (1511/10000)⟩⟩]
def state48 : List Endpoint := [⟨26, true, (1511/10000)⟩, ⟨478, true, (35163/250000)⟩, ⟨126, true, (109031/500000)⟩, ⟨16, true, (33701/250000)⟩, ⟨567, true, (11037/100000)⟩, ⟨578, true, (164961/1000000)⟩, ⟨457, true, (5219/40000)⟩, ⟨179, true, (122183/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨26, true, (1511/10000)⟩, ⟨478, true, (35163/250000)⟩, ⟨126, true, (109031/500000)⟩, ⟨16, true, (33701/250000)⟩, ⟨567, true, (11037/100000)⟩, ⟨578, true, (164961/1000000)⟩, ⟨457, true, (5219/40000)⟩, ⟨179, true, (122183/1000000)⟩, ⟨678, true, (48739/500000)⟩, ⟨469, true, (207451/1000000)⟩, ⟨467, true, (70647/500000)⟩, ⟨146, true, (35721/100000)⟩, ⟨689, true, (66379/500000)⟩, ⟨568, true, (122677/1000000)⟩, ⟨456, true, (142411/1000000)⟩, ⟨269, false, (287079/500000)⟩, ⟨89, true, (36873/100000)⟩, ⟨69, true, (79229/250000)⟩, ⟨38, true, (298503/1000000)⟩, ⟨34, true, (189551/500000)⟩, ⟨78, true, (78241/500000)⟩, ⟨269, true, (22277/100000)⟩, ⟨256, true, (25107/200000)⟩, ⟨79, true, (3743/40000)⟩, ⟨789, true, (118673/1000000)⟩, ⟨149, true, (121893/1000000)⟩, ⟨28, true, (336973/1000000)⟩, ⟨25, true, (5211/15625)⟩, ⟨167, true, (49337/500000)⟩, ⟨136, true, (58889/500000)⟩, ⟨137, true, (25457/200000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (401/4000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 21, 22, 25, 26, 27, 28, 30, 32, 33, 37, 49, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [40, 54, 5, 56, 27, 84, 26], ⟨27, true, (147577/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [41, 55, 6, 57, 84, 33, 19], ⟨37, true, (27481/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [41, 26, 9, 56, 5, 79, 19], ⟨67, true, (130369/1000000)⟩⟩, ⟨.polynomial 33, [2, 83, 73], ⟨25, true, (333577/1000000)⟩⟩, ⟨.polynomial 34, [4, 81, 73], ⟨28, true, (3371/10000)⟩⟩, ⟨.polynomial 35, [3, 28, 66], ⟨39, true, (406423/1000000)⟩⟩, ⟨.polynomial 36, [87, 86, 12], ⟨45, true, (12659/40000)⟩⟩, ⟨.polynomial 37, [87, 27, 12], ⟨58, true, (414443/1000000)⟩⟩]
def state49 : List Endpoint := [⟨58, true, (414443/1000000)⟩, ⟨45, true, (12659/40000)⟩, ⟨39, true, (406423/1000000)⟩, ⟨28, true, (3371/10000)⟩, ⟨25, true, (333577/1000000)⟩, ⟨67, true, (130369/1000000)⟩, ⟨37, true, (27481/125000)⟩, ⟨27, true, (147577/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 38, [5, 31, 61], ⟨69, true, (19809/62500)⟩⟩, ⟨.polynomial 70, [31, 78, 22], ⟨258, true, (85303/250000)⟩⟩, ⟨.polynomial 39, [12, 79, 41], ⟨128, true, (54609/125000)⟩⟩, ⟨.polynomial 71, [80, 32, 23], ⟨289, true, (28033/62500)⟩⟩, ⟨.polynomial 40, [79, 76, 22], ⟨347, true, (163647/500000)⟩⟩, ⟨.polynomial 41, [80, 75, 22], ⟨349, true, (393451/1000000)⟩⟩, ⟨.polynomial 44, [78, 77, 22], ⟨378, true, (141739/500000)⟩⟩, ⟨.polynomial 45, [78, 77, 27], ⟨389, true, (159379/500000)⟩⟩]
def state50 : List Endpoint := [⟨389, true, (159379/500000)⟩, ⟨378, true, (141739/500000)⟩, ⟨349, true, (393451/1000000)⟩, ⟨347, true, (163647/500000)⟩, ⟨289, true, (28033/62500)⟩, ⟨128, true, (54609/125000)⟩, ⟨258, true, (85303/250000)⟩, ⟨69, true, (19809/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 46, [74, 17, 70], ⟨148, true, (81663/250000)⟩⟩, ⟨.polynomial 47, [73, 22, 71], ⟨158, true, (350961/1000000)⟩⟩, ⟨.polynomial 48, [46, 25, 71], ⟨169, true, (313857/1000000)⟩⟩, ⟨.polynomial 51, [79, 44, 78, 2, 55], ⟨489, true, (68161/500000)⟩⟩, ⟨.polynomial 52, [13, 75, 58, 79, 56], ⟨59, true, (126651/1000000)⟩⟩, ⟨.polynomial 53, [81, 76, 80, 3, 57], ⟨589, true, (134929/1000000)⟩⟩, ⟨.polynomial 54, [106, 5, 104, 11, 70], ⟨18, true, (173721/1000000)⟩⟩, ⟨.polynomial 72, [15, 92, 100, 13, 75], ⟨568, true, (24553/200000)⟩⟩]
def state51 : List Endpoint := [⟨568, true, (24553/200000)⟩, ⟨18, true, (173721/1000000)⟩, ⟨589, true, (134929/1000000)⟩, ⟨59, true, (126651/1000000)⟩, ⟨489, true, (68161/500000)⟩, ⟨169, true, (313857/1000000)⟩, ⟨158, true, (350961/1000000)⟩, ⟨148, true, (81663/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 73, [101, 12, 40, 93, 76], ⟨689, true, (66387/500000)⟩⟩, ⟨.polynomial 55, [12, 4, 86, 18, 11, 105, 76], ⟨479, true, (122619/1000000)⟩⟩, ⟨.polynomial 56, [11, 5, 10, 106, 87, 18, 77], ⟨789, true, (118757/1000000)⟩⟩, ⟨.polynomial 59, [89, 22, 18, 101, 21, 96, 73], ⟨36, true, (2813/25000)⟩⟩, ⟨.polynomial 61, [101, 57, 42, 65, 99, 93, 72], ⟨256, true, (3923/31250)⟩⟩, ⟨.polynomial 62, [113, 86, 6, 100, 24, 40, 76], ⟨46, true, (17367/100000)⟩⟩, ⟨.polynomial 17, [106, 11, 102, 92, 67, 39, 74], ⟨269, true, (222809/1000000)⟩⟩, ⟨.polynomial 18, [50, 85, 113, 16, 63, 32, 75], ⟨78, true, (156527/1000000)⟩⟩]
def state52 : List Endpoint := [⟨78, true, (156527/1000000)⟩, ⟨269, true, (222809/1000000)⟩, ⟨46, true, (17367/100000)⟩, ⟨256, true, (3923/31250)⟩, ⟨36, true, (2813/25000)⟩, ⟨789, true, (118757/1000000)⟩, ⟨479, true, (122619/1000000)⟩, ⟨689, true, (66387/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨78, true, (156527/1000000)⟩, ⟨269, true, (222809/1000000)⟩, ⟨46, true, (17367/100000)⟩, ⟨256, true, (3923/31250)⟩, ⟨36, true, (2813/25000)⟩, ⟨789, true, (118757/1000000)⟩, ⟨479, true, (122619/1000000)⟩, ⟨689, true, (66387/500000)⟩, ⟨568, true, (24553/200000)⟩, ⟨589, true, (134929/1000000)⟩, ⟨59, true, (126651/1000000)⟩, ⟨489, true, (68161/500000)⟩, ⟨169, true, (313857/1000000)⟩, ⟨148, true, (81663/250000)⟩, ⟨349, true, (393451/1000000)⟩, ⟨347, true, (163647/500000)⟩, ⟨69, true, (19809/62500)⟩, ⟨45, true, (12659/40000)⟩, ⟨28, true, (3371/10000)⟩, ⟨25, true, (333577/1000000)⟩, ⟨67, true, (130369/1000000)⟩, ⟨37, true, (27481/125000)⟩, ⟨27, true, (147577/1000000)⟩, ⟨26, true, (1511/10000)⟩, ⟨478, true, (35163/250000)⟩, ⟨567, true, (11037/100000)⟩, ⟨578, true, (164961/1000000)⟩, ⟨269, false, (287079/500000)⟩, ⟨79, true, (3743/40000)⟩, ⟨149, true, (121893/1000000)⟩, ⟨167, true, (49337/500000)⟩, ⟨137, true, (25457/200000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (10593/15625)⟩, ⟨56, false, (703799/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 19, 23, 25, 27, 28, 29, 30, 31, 32, 33, 36, 37, 47, 55, 57, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 65, [4, 2, 66], ⟨34, true, (37919/100000)⟩⟩, ⟨.polynomial 66, [5, 76, 64], ⟨38, true, (7463/25000)⟩⟩, ⟨.polynomial 20, [81, 30, 8], ⟨49, true, (154597/500000)⟩⟩, ⟨.polynomial 21, [81, 3, 29], ⟨58, true, (51811/125000)⟩⟩, ⟨.polynomial 22, [4, 32, 9], ⟨89, true, (368859/1000000)⟩⟩, ⟨.polynomial 67, [8, 73, 13], ⟨258, true, (341301/1000000)⟩⟩, ⟨.polynomial 23, [74, 7, 13], ⟨289, true, (448583/1000000)⟩⟩, ⟨.polynomial 68, [19, 34], ⟨129, true, (17213/125000)⟩⟩]
def state53 : List Endpoint := [⟨129, true, (17213/125000)⟩, ⟨289, true, (448583/1000000)⟩, ⟨258, true, (341301/1000000)⟩, ⟨89, true, (368859/1000000)⟩, ⟨58, true, (51811/125000)⟩, ⟨49, true, (154597/500000)⟩, ⟨38, true, (7463/25000)⟩, ⟨34, true, (37919/100000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 29, [23, 53], ⟨357, true, (11177/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [61, 77, 84, 32, 5, 3], ⟨568, true, (122787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [62, 78, 85, 33, 5, 3], ⟨689, true, (132803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [62, 2, 89, 32, 61, 52], ⟨378, false, (95553/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [62, 75, 87, 16, 92, 79, 25], ⟨146, true, (178611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [63, 76, 88, 17, 92, 28, 37], ⟨467, true, (35329/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [64, 77, 89, 18, 11, 28, 25], ⟨469, true, (103743/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [64, 21, 43, 94, 90, 72, 4], ⟨678, true, (97483/1000000)⟩⟩]
def state54 : List Endpoint := [⟨678, true, (97483/1000000)⟩, ⟨469, true, (103743/500000)⟩, ⟨467, true, (35329/250000)⟩, ⟨146, true, (178611/500000)⟩, ⟨378, false, (95553/200000)⟩, ⟨689, true, (132803/1000000)⟩, ⟨568, true, (122787/1000000)⟩, ⟨357, true, (11177/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [52, 41, 36, 94, 92, 71, 28], ⟨179, true, (15273/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [52, 70, 45, 37, 13, 7, 26], ⟨578, true, (10321/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [52, 4, 82, 84, 51, 98, 95], ⟨16, true, (67403/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [62, 4, 81, 85, 57, 90, 11], ⟨126, true, (109041/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 76, 51, 11, 85, 80, 33], ⟨478, true, (2198/15625)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [9, 5, 84, 85, 104, 43, 39], ⟨26, true, (151139/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [62, 76, 4, 78, 41, 104, 40], ⟨27, true, (147599/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [63, 77, 5, 79, 104, 56, 21], ⟨37, true, (4397/20000)⟩⟩]
def state55 : List Endpoint := [⟨37, true, (4397/20000)⟩, ⟨27, true, (147599/1000000)⟩, ⟨26, true, (151139/1000000)⟩, ⟨478, true, (2198/15625)⟩, ⟨126, true, (109041/500000)⟩, ⟨16, true, (67403/500000)⟩, ⟨578, true, (10321/62500)⟩, ⟨179, true, (15273/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [63, 29, 7, 78, 5, 99, 40], ⟨67, true, (130379/1000000)⟩⟩, ⟨.polynomial 33, [2, 103, 94], ⟨25, true, (333599/1000000)⟩⟩, ⟨.polynomial 34, [4, 101, 94], ⟨28, true, (337139/1000000)⟩⟩, ⟨.polynomial 35, [3, 55, 88], ⟨39, true, (16257/40000)⟩⟩, ⟨.polynomial 37, [106, 28, 10], ⟨58, true, (414663/1000000)⟩⟩, ⟨.polynomial 38, [4, 57, 82], ⟨69, true, (158477/500000)⟩⟩, ⟨.polynomial 70, [33, 98, 20], ⟨258, true, (341323/1000000)⟩⟩, ⟨.polynomial 39, [11, 99, 63], ⟨128, true, (109223/250000)⟩⟩]
def state56 : List Endpoint := [⟨128, true, (109223/250000)⟩, ⟨258, true, (341323/1000000)⟩, ⟨69, true, (158477/500000)⟩, ⟨58, true, (414663/1000000)⟩, ⟨39, true, (16257/40000)⟩, ⟨28, true, (337139/1000000)⟩, ⟨25, true, (333599/1000000)⟩, ⟨67, true, (130379/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨128, true, (109223/250000)⟩, ⟨258, true, (341323/1000000)⟩, ⟨69, true, (158477/500000)⟩, ⟨58, true, (414663/1000000)⟩, ⟨39, true, (16257/40000)⟩, ⟨28, true, (337139/1000000)⟩, ⟨25, true, (333599/1000000)⟩, ⟨67, true, (130379/1000000)⟩, ⟨27, true, (147599/1000000)⟩, ⟨26, true, (151139/1000000)⟩, ⟨478, true, (2198/15625)⟩, ⟨578, true, (10321/62500)⟩, ⟨179, true, (15273/125000)⟩, ⟨678, true, (97483/1000000)⟩, ⟨469, true, (103743/500000)⟩, ⟨467, true, (35329/250000)⟩, ⟨146, true, (178611/500000)⟩, ⟨378, false, (95553/200000)⟩, ⟨689, true, (132803/1000000)⟩, ⟨89, true, (368859/1000000)⟩, ⟨34, true, (37919/100000)⟩, ⟨269, true, (222809/1000000)⟩, ⟨256, true, (3923/31250)⟩, ⟨59, true, (126651/1000000)⟩, ⟨45, true, (12659/40000)⟩, ⟨79, true, (3743/40000)⟩, ⟨149, true, (121893/1000000)⟩, ⟨167, true, (49337/500000)⟩, ⟨137, true, (25457/200000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (10593/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52680584873/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 27, 31, 33, 35, 42, 49, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 71, [61, 21, 18], ⟨289, true, (112153/250000)⟩⟩, ⟨.polynomial 40, [60, 58, 16], ⟨347, true, (81829/250000)⟩⟩, ⟨.polynomial 41, [61, 57, 16], ⟨349, true, (196743/500000)⟩⟩, ⟨.polynomial 44, [60, 59, 16], ⟨378, true, (283483/1000000)⟩⟩, ⟨.polynomial 45, [60, 59, 22], ⟨389, true, (318803/1000000)⟩⟩, ⟨.polynomial 46, [56, 15, 52], ⟨148, true, (20417/62500)⟩⟩, ⟨.polynomial 47, [55, 17, 53], ⟨158, true, (10973/31250)⟩⟩, ⟨.polynomial 48, [34, 19, 53], ⟨169, true, (156929/500000)⟩⟩]
def state57 : List Endpoint := [⟨169, true, (156929/500000)⟩, ⟨158, true, (10973/31250)⟩, ⟨148, true, (20417/62500)⟩, ⟨389, true, (318803/1000000)⟩, ⟨378, true, (283483/1000000)⟩, ⟨349, true, (196743/500000)⟩, ⟨347, true, (81829/250000)⟩, ⟨289, true, (112153/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 51, [61, 34, 60, 2, 40], ⟨489, true, (17041/125000)⟩⟩, ⟨.polynomial 53, [62, 57, 61, 2, 41], ⟨589, true, (67491/500000)⟩⟩, ⟨.polynomial 54, [84, 4, 82, 10, 51], ⟨18, true, (17373/100000)⟩⟩, ⟨.polynomial 72, [14, 72, 78, 12, 56], ⟨568, true, (122819/1000000)⟩⟩, ⟨.polynomial 73, [79, 11, 31, 73, 57], ⟨689, true, (16601/125000)⟩⟩, ⟨.polynomial 55, [11, 36, 67, 37, 10, 83, 57], ⟨479, true, (61313/500000)⟩⟩, ⟨.polynomial 56, [10, 37, 9, 84, 68, 17, 58], ⟨789, true, (59393/500000)⟩⟩, ⟨.polynomial 59, [70, 20, 17, 79, 19, 76, 54], ⟨36, true, (4501/40000)⟩⟩]
def state58 : List Endpoint := [⟨36, true, (4501/40000)⟩, ⟨789, true, (59393/500000)⟩, ⟨479, true, (61313/500000)⟩, ⟨689, true, (16601/125000)⟩, ⟨568, true, (122819/1000000)⟩, ⟨18, true, (17373/100000)⟩, ⟨589, true, (67491/500000)⟩, ⟨489, true, (17041/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 62, [90, 66, 5, 78, 21, 32, 56], ⟨46, true, (43423/250000)⟩⟩, ⟨.polynomial 17, [83, 9, 80, 72, 50, 31, 54], ⟨269, true, (222821/1000000)⟩⟩, ⟨.polynomial 18, [38, 65, 90, 14, 47, 28, 55], ⟨78, true, (156541/1000000)⟩⟩, ⟨.polynomial 65, [3, 2, 78], ⟨34, true, (379217/1000000)⟩⟩, ⟨.polynomial 66, [4, 87, 76], ⟨38, true, (11941/40000)⟩⟩, ⟨.polynomial 20, [92, 46, 7], ⟨49, true, (309201/1000000)⟩⟩, ⟨.polynomial 21, [92, 3, 33], ⟨58, true, (414677/1000000)⟩⟩, ⟨.polynomial 22, [4, 48, 8], ⟨89, true, (184451/500000)⟩⟩]
def state59 : List Endpoint := [⟨89, true, (184451/500000)⟩, ⟨58, true, (414677/1000000)⟩, ⟨49, true, (309201/1000000)⟩, ⟨38, true, (11941/40000)⟩, ⟨34, true, (379217/1000000)⟩, ⟨78, true, (156541/1000000)⟩, ⟨269, true, (222821/1000000)⟩, ⟨46, true, (43423/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 67, [46, 85, 12], ⟨258, true, (68271/200000)⟩⟩, ⟨.polynomial 23, [86, 7, 12], ⟨289, true, (448629/1000000)⟩⟩, ⟨.polynomial 29, [24, 64], ⟨357, true, (44711/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [72, 88, 94, 36, 4, 2], ⟨568, true, (122827/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [73, 89, 95, 37, 4, 2], ⟨689, true, (66409/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [72, 85, 96, 13, 100, 27, 39], ⟨467, true, (35331/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [73, 86, 97, 14, 8, 27, 21], ⟨469, true, (25937/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [73, 17, 56, 102, 98, 81, 2], ⟨678, true, (19497/200000)⟩⟩]
def state60 : List Endpoint := [⟨678, true, (19497/200000)⟩, ⟨469, true, (25937/125000)⟩, ⟨467, true, (35331/250000)⟩, ⟨689, true, (66409/500000)⟩, ⟨568, true, (122827/1000000)⟩, ⟨357, true, (44711/250000)⟩, ⟨289, true, (448629/1000000)⟩, ⟨258, true, (68271/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨678, true, (19497/200000)⟩, ⟨469, true, (25937/125000)⟩, ⟨467, true, (35331/250000)⟩, ⟨689, true, (66409/500000)⟩, ⟨568, true, (122827/1000000)⟩, ⟨357, true, (44711/250000)⟩, ⟨89, true, (184451/500000)⟩, ⟨58, true, (414677/1000000)⟩, ⟨38, true, (11941/40000)⟩, ⟨34, true, (379217/1000000)⟩, ⟨78, true, (156541/1000000)⟩, ⟨269, true, (222821/1000000)⟩, ⟨789, true, (59393/500000)⟩, ⟨589, true, (67491/500000)⟩, ⟨169, true, (156929/500000)⟩, ⟨148, true, (20417/62500)⟩, ⟨69, true, (158477/500000)⟩, ⟨28, true, (337139/1000000)⟩, ⟨25, true, (333599/1000000)⟩, ⟨67, true, (130379/1000000)⟩, ⟨27, true, (147599/1000000)⟩, ⟨179, true, (15273/125000)⟩, ⟨378, false, (95553/200000)⟩, ⟨59, true, (126651/1000000)⟩, ⟨45, true, (12659/40000)⟩, ⟨79, true, (3743/40000)⟩, ⟨137, true, (25457/200000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (10593/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨289, false, (220/251)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 13, 14, 17, 22, 24, 26, 34, 37, 38, 39, 40, 44, 49, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [29, 42, 25, 19, 7, 4, 13], ⟨578, true, (165199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [29, 3, 53, 55, 28, 67, 64], ⟨16, true, (134807/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 47, 28, 7, 55, 50, 17], ⟨478, true, (140679/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [25, 3, 54, 55, 72, 23, 20], ⟨26, true, (151151/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [37, 47, 3, 49, 22, 72, 21], ⟨27, true, (73803/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 48, 4, 50, 72, 32, 13], ⟨37, true, (219851/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [38, 18, 27, 49, 4, 67, 22], ⟨67, true, (65191/500000)⟩⟩, ⟨.polynomial 34, [3, 68, 63], ⟨28, true, (337151/1000000)⟩⟩]
def state61 : List Endpoint := [⟨28, true, (337151/1000000)⟩, ⟨67, true, (65191/500000)⟩, ⟨37, true, (219851/1000000)⟩, ⟨27, true, (73803/500000)⟩, ⟨26, true, (151151/1000000)⟩, ⟨478, true, (140679/1000000)⟩, ⟨16, true, (134807/1000000)⟩, ⟨578, true, (165199/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 35, [2, 33, 57], ⟨39, true, (203213/500000)⟩⟩, ⟨.polynomial 37, [73, 19, 8], ⟨58, true, (20737/50000)⟩⟩, ⟨.polynomial 38, [3, 35, 52], ⟨69, true, (316957/1000000)⟩⟩, ⟨.polynomial 71, [67, 22, 14], ⟨289, true, (448639/1000000)⟩⟩, ⟨.polynomial 40, [66, 64, 14], ⟨347, true, (81831/250000)⟩⟩, ⟨.polynomial 41, [67, 63, 14], ⟨349, true, (49187/125000)⟩⟩, ⟨.polynomial 44, [66, 65, 14], ⟨378, true, (56697/200000)⟩⟩, ⟨.polynomial 45, [66, 65, 18], ⟨389, true, (159409/500000)⟩⟩]
def state62 : List Endpoint := [⟨389, true, (159409/500000)⟩, ⟨378, true, (56697/200000)⟩, ⟨349, true, (49187/125000)⟩, ⟨347, true, (81831/250000)⟩, ⟨289, true, (448639/1000000)⟩, ⟨69, true, (316957/1000000)⟩, ⟨58, true, (20737/50000)⟩, ⟨39, true, (203213/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 46, [63, 13, 59], ⟨148, true, (326679/1000000)⟩⟩, ⟨.polynomial 73, [78, 5, 23, 73, 58], ⟨689, true, (132819/1000000)⟩⟩, ⟨.polynomial 55, [5, 41, 67, 42, 4, 82, 58], ⟨479, true, (30657/250000)⟩⟩, ⟨.polynomial 56, [4, 42, 3, 83, 68, 9, 59], ⟨789, true, (29699/250000)⟩⟩, ⟨.polynomial 59, [70, 12, 9, 78, 11, 76, 57], ⟨36, true, (112527/1000000)⟩⟩, ⟨.polynomial 17, [81, 35, 78, 71, 52, 22, 56], ⟨269, true, (27853/125000)⟩⟩, ⟨.polynomial 18, [31, 65, 88, 7, 49, 19, 57], ⟨78, true, (78273/500000)⟩⟩, ⟨.polynomial 22, [0, 48, 3], ⟨89, true, (368917/1000000)⟩⟩]
def state63 : List Endpoint := [⟨89, true, (368917/1000000)⟩, ⟨78, true, (78273/500000)⟩, ⟨269, true, (27853/125000)⟩, ⟨36, true, (112527/1000000)⟩, ⟨789, true, (29699/250000)⟩, ⟨479, true, (30657/250000)⟩, ⟨689, true, (132819/1000000)⟩, ⟨148, true, (326679/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨89, true, (368917/1000000)⟩, ⟨269, true, (27853/125000)⟩, ⟨36, true, (112527/1000000)⟩, ⟨479, true, (30657/250000)⟩, ⟨689, true, (132819/1000000)⟩, ⟨148, true, (326679/1000000)⟩, ⟨347, true, (81831/250000)⟩, ⟨28, true, (337151/1000000)⟩, ⟨27, true, (73803/500000)⟩, ⟨26, true, (151151/1000000)⟩, ⟨478, true, (140679/1000000)⟩, ⟨378, false, (95553/200000)⟩, ⟨79, true, (3743/40000)⟩, ⟨137, true, (25457/200000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨28, false, (143682123/251000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 2, 3, 5, 6, 7, 11, 16, 19, 20, 21, 46, 49, 50, 54, 58, 60, 62, 63, 65, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 89, 92, 93] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 23, [31, 1, 4], ⟨289, true, (448643/1000000)⟩⟩, ⟨.polynomial 29, [7, 17], ⟨357, true, (5589/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [21, 33, 36, 11, 2, 1], ⟨689, true, (132823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [21, 29, 37, 5, 40, 9, 13], ⟨467, true, (141327/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [21, 7, 16, 41, 38, 27, 1], ⟨678, true, (48743/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 27, 18, 3, 33, 30, 10], ⟨478, true, (70341/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [17, 1, 32, 33, 45, 14, 13], ⟨26, true, (75577/500000)⟩⟩, ⟨.polynomial 34, [0, 41, 38], ⟨28, true, (168577/500000)⟩⟩]
def state64 : List Endpoint := [⟨28, true, (168577/500000)⟩, ⟨26, true, (75577/500000)⟩, ⟨478, true, (70341/500000)⟩, ⟨678, true, (48743/500000)⟩, ⟨467, true, (141327/1000000)⟩, ⟨689, true, (132823/1000000)⟩, ⟨357, true, (5589/31250)⟩, ⟨289, true, (448643/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 40, [37, 35, 4], ⟨347, true, (327327/1000000)⟩⟩, ⟨.polynomial 46, [33, 3, 29], ⟨148, true, (163341/500000)⟩⟩]
def state65 : List Endpoint := [⟨148, true, (163341/500000)⟩, ⟨347, true, (327327/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-168577/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-163341/500000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-327327/1000000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
def factor24 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
def factor29 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (168577/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((168577/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (163341/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((163341/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (327327/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((327327/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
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
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((9339/62500),(575457/1000000)), ((25609/200000),(469703/1000000)), ((268327/500000),(219059/250000)), ((268549/500000),(875703/1000000)), ((268549/500000),(219059/250000)), ((268549/500000),(875703/1000000)), ((419749/1000000),(839149/1000000)), ((124299/1000000),(488713/1000000)), ((128049/1000000),(613083/1000000)), ((39157/100000),(391359/500000)), ((714749/1000000),1), ((124297/1000000),(137261/250000)), ((25609/200000),(31657/55000)), ((714749/1000000),1)]

def box0 : Box := [((37009/250000),(31657/55000)), ((63833/500000),(470329/1000000)), ((535943/1000000),(43819/50000)), ((536009/1000000),(220/251)), ((535983/1000000),(220/251)), ((535983/1000000),(437903/500000)), ((26197/62500),(420089/500000)), ((31/251),(495221/1000000)), ((31/251),(307631/500000)), ((389273/1000000),(156699/200000)), ((89269/125000),1), ((62097/500000),(549813/1000000)), ((63833/500000),(31657/55000)), ((89269/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(37009/250000)⟩, ⟨1,1,true,(63833/500000)⟩, ⟨2,12,true,(63833/500000)⟩, ⟨3,11,true,(62097/500000)⟩, ⟨4,2,false,(43819/50000)⟩, ⟨5,11,false,(549813/1000000)⟩, ⟨6,3,true,(536009/1000000)⟩, ⟨7,5,false,(437903/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((37009/250000),(31657/55000)), ((63833/500000),(470329/1000000)), ((535943/1000000),(43819/50000)), ((536009/1000000),(437903/500000)), ((535983/1000000),(220/251)), ((536009/1000000),(437903/500000)), ((26197/62500),(420061/500000)), ((31053/250000),(490459/1000000)), ((127787/1000000),(306717/500000)), ((389273/1000000),(783229/1000000)), ((89269/125000),1), ((62097/500000),(549813/1000000)), ((63833/500000),(31657/55000)), ((89269/125000),1)]
def cutGroup1 : List Cut := [⟨8,7,true,(31053/250000)⟩, ⟨9,6,false,(420061/500000)⟩, ⟨10,8,true,(127787/1000000)⟩, ⟨11,8,false,(306717/500000)⟩, ⟨12,9,false,(783229/1000000)⟩, ⟨13,7,false,(490459/1000000)⟩, ⟨14,3,false,(437903/500000)⟩, ⟨14,5,true,(536009/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((37009/250000),(31657/55000)), ((63833/500000),(470329/1000000)), ((535983/1000000),(876263/1000000)), ((536009/1000000),(109471/125000)), ((535983/1000000),(876263/1000000)), ((536009/1000000),(109471/125000)), ((26197/62500),(420061/500000)), ((31053/250000),(490459/1000000)), ((127787/1000000),(306717/500000)), ((389273/1000000),(783229/1000000)), ((89269/125000),1), ((31053/250000),(549813/1000000)), ((63897/500000),(31657/55000)), ((89269/125000),1)]
def cutGroup2 : List Cut := [⟨15,2,true,(535983/1000000)⟩, ⟨15,4,false,(43819/50000)⟩, ⟨16,11,true,(31053/250000)⟩, ⟨17,2,false,(876263/1000000)⟩, ⟨18,4,false,(876263/1000000)⟩, ⟨19,3,false,(109471/125000)⟩, ⟨20,5,false,(109471/125000)⟩, ⟨21,12,true,(63897/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((37009/250000),(57547/100000)), ((63897/500000),(234879/500000)), ((535983/1000000),(876263/1000000)), ((536009/1000000),(109471/125000)), ((536009/1000000),(876263/1000000)), ((536009/1000000),(109471/125000)), ((419239/1000000),(420061/500000)), ((31053/250000),(490459/1000000)), ((127787/1000000),(306717/500000)), ((390791/1000000),(783229/1000000)), ((714239/1000000),1), ((31053/250000),(549813/1000000)), ((63897/500000),(31657/55000)), ((714239/1000000),1)]
def cutGroup3 : List Cut := [⟨22,1,true,(63897/500000)⟩, ⟨23,4,true,(536009/1000000)⟩, ⟨24,0,false,(57547/100000)⟩, ⟨25,1,false,(234879/500000)⟩, ⟨26,6,true,(419239/1000000)⟩, ⟨27,9,true,(390791/1000000)⟩, ⟨28,10,true,(714239/1000000)⟩, ⟨28,13,true,(714239/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((9297/62500),(57547/100000)), ((1599/12500),(234879/500000)), ((535983/1000000),(876247/1000000)), ((268327/500000),(109471/125000)), ((536009/1000000),(876263/1000000)), ((536009/1000000),(109471/125000)), ((419239/1000000),(420061/500000)), ((31053/250000),(490459/1000000)), ((127787/1000000),(306717/500000)), ((390791/1000000),(783229/1000000)), ((714239/1000000),1), ((62137/500000),(274543/500000)), ((1599/12500),(31657/55000)), ((714239/1000000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(9297/62500)⟩, ⟨1,1,true,(1599/12500)⟩, ⟨2,12,true,(1599/12500)⟩, ⟨3,11,true,(62137/500000)⟩, ⟨4,2,false,(876247/1000000)⟩, ⟨29,3,true,(536637/1000000)⟩, ⟨5,11,false,(274543/500000)⟩, ⟨6,3,true,(268327/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((9297/62500),(57547/100000)), ((1599/12500),(234879/500000)), ((535983/1000000),(876247/1000000)), ((268327/500000),(437863/500000)), ((536009/1000000),(876263/1000000)), ((536009/1000000),(437863/500000)), ((419239/1000000),(839361/1000000)), ((124277/1000000),(489009/1000000)), ((127927/1000000),(153291/250000)), ((390791/1000000),(24461/31250)), ((714239/1000000),1), ((62137/500000),(274543/500000)), ((1599/12500),(31657/55000)), ((714239/1000000),1)]
def cutGroup5 : List Cut := [⟨7,5,false,(437863/500000)⟩, ⟨8,7,true,(124277/1000000)⟩, ⟨9,6,false,(839361/1000000)⟩, ⟨10,8,true,(127927/1000000)⟩, ⟨11,8,false,(153291/250000)⟩, ⟨12,9,false,(24461/31250)⟩, ⟨13,7,false,(489009/1000000)⟩, ⟨14,3,false,(437863/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((9297/62500),(57547/100000)), ((1599/12500),(469721/1000000)), ((536009/1000000),(876247/1000000)), ((268327/500000),(437863/500000)), ((268327/500000),(876247/1000000)), ((268327/500000),(437863/500000)), ((419263/1000000),(839361/1000000)), ((124277/1000000),(489009/1000000)), ((127927/1000000),(153291/250000)), ((391021/1000000),(24461/31250)), ((357131/500000),1), ((62137/500000),(274543/500000)), ((1599/12500),(31657/55000)), ((714239/1000000),1)]
def cutGroup6 : List Cut := [⟨14,5,true,(268327/500000)⟩, ⟨15,2,true,(536009/1000000)⟩, ⟨15,4,false,(876247/1000000)⟩, ⟨23,4,true,(268327/500000)⟩, ⟨25,1,false,(469721/1000000)⟩, ⟨26,6,true,(419263/1000000)⟩, ⟨27,9,true,(391021/1000000)⟩, ⟨28,10,true,(357131/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((9339/62500),(57547/100000)), ((25609/200000),(469721/1000000)), ((536009/1000000),(219059/250000)), ((53669/100000),(437863/500000)), ((268327/500000),(876247/1000000)), ((268327/500000),(437863/500000)), ((419263/1000000),(839361/1000000)), ((124277/1000000),(489009/1000000)), ((127927/1000000),(153291/250000)), ((391021/1000000),(24461/31250)), ((357131/500000),1), ((124297/1000000),(137261/250000)), ((25609/200000),(31657/55000)), ((357131/500000),1)]
def cutGroup7 : List Cut := [⟨28,13,true,(357131/500000)⟩, ⟨0,0,true,(9339/62500)⟩, ⟨1,1,true,(25609/200000)⟩, ⟨2,12,true,(25609/200000)⟩, ⟨3,11,true,(124297/1000000)⟩, ⟨4,2,false,(219059/250000)⟩, ⟨29,3,true,(53669/100000)⟩, ⟨5,11,false,(137261/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((9339/62500),(57547/100000)), ((25609/200000),(469721/1000000)), ((536009/1000000),(219059/250000)), ((268549/500000),(437863/500000)), ((268327/500000),(876247/1000000)), ((268327/500000),(875703/1000000)), ((419263/1000000),(839149/1000000)), ((124299/1000000),(488713/1000000)), ((128049/1000000),(613083/1000000)), ((391021/1000000),(391359/500000)), ((357131/500000),1), ((124297/1000000),(137261/250000)), ((25609/200000),(31657/55000)), ((357131/500000),1)]
def cutGroup8 : List Cut := [⟨6,3,true,(268549/500000)⟩, ⟨7,5,false,(875703/1000000)⟩, ⟨8,7,true,(124299/1000000)⟩, ⟨9,6,false,(839149/1000000)⟩, ⟨10,8,true,(128049/1000000)⟩, ⟨11,8,false,(613083/1000000)⟩, ⟨12,9,false,(391359/500000)⟩, ⟨13,7,false,(488713/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((9339/62500),(575457/1000000)), ((25609/200000),(469703/1000000)), ((268327/500000),(219059/250000)), ((268549/500000),(875703/1000000)), ((268549/500000),(219059/250000)), ((268549/500000),(875703/1000000)), ((419749/1000000),(839149/1000000)), ((124299/1000000),(488713/1000000)), ((128049/1000000),(613083/1000000)), ((391021/1000000),(391359/500000)), ((357131/500000),1), ((124297/1000000),(137261/250000)), ((25609/200000),(31657/55000)), ((357131/500000),1)]
def cutGroup9 : List Cut := [⟨14,3,false,(875703/1000000)⟩, ⟨14,5,true,(268549/500000)⟩, ⟨15,2,true,(268327/500000)⟩, ⟨15,4,false,(219059/250000)⟩, ⟨23,4,true,(268549/500000)⟩, ⟨24,0,false,(575457/1000000)⟩, ⟨25,1,false,(469703/1000000)⟩, ⟨26,6,true,(419749/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨27,9,true,(39157/100000)⟩, ⟨28,10,true,(714749/1000000)⟩, ⟨28,13,true,(714749/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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
    (hbox : BoundsRppmmmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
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
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  exact coordinate_bounds p hbox hs hstate65


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((87441715939/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-18482650523/440000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((20829453091/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-2927749107/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((4571439799/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((1906378573/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-540218962011/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((27939927873/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,9,0) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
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
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨148, false, (375703/500000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨125, false, (825705167699/1000000000000)⟩, ⟨248, false, (65519221873/100000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨89, false, (47577125439/55000000000)⟩, ⟨58, false, (218148295493/250000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨14, false, (726279/1000000)⟩, ⟨45, false, (160589267487/250000000000)⟩, ⟨39, false, (12989235149/15625000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (104817919257/125000000000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124297/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (30941/250000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨34, true, (89367700699/250000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (206153274259/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((206153274259/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (375703/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((375703/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (115822703033/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((115822703033/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (219059/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((219059/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (821166127127/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((821166127127/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (875703/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((875703/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (57888441061/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((57888441061/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (174391/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((174391/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (166775189669/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((166775189669/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (825705167699/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((825705167699/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (65519221873/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((65519221873/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (875703/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((875703/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (655193103273/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((655193103273/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (47577125439/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((47577125439/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (218148295493/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((218148295493/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (80093628267/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((80093628267/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (726279/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((726279/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (160589267487/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((160589267487/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (12989235149/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12989235149/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (280641178949/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((280641178949/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (219059/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((219059/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (104817919257/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((104817919257/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (5836948777819/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((5836948777819/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (114414989483/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((114414989483/200000000000))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (4,5,1) true (124297/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-124297/1000000))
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
    floor_seed hs (3,5,1) true (67111558939/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-67111558939/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (30941/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-30941/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (268549/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-268549/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (174294832301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-174294832301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (8386255379/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-8386255379/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (89367700699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-89367700699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(-1,[346, 89]), (1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,2,4,8⟩
def clause : Clause := [[(-1,[12, 148]), (-1,[14, 128]), (1,[18, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 2 4 5
def clause : Clause := [[(1,[24, 568]), (-1,[245, 68]), (-1,[45, 268]), (-1,[25, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def terms : SignedPoly := earSupportTerms (2,0,1,9,8) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 0 1 9 8 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [90, 78, 87, 80, 27], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 1, [86, 78, 85, 80, 20], ⟨37, true, (6473/50000)⟩⟩, ⟨.polynomial 2, [94, 68, 92, 72, 29], ⟨123, true, (21999/200000)⟩⟩, ⟨.polynomial 3, [93, 67, 90, 69, 13], ⟨24, true, (210819/1000000)⟩⟩, ⟨.polynomial 4, [88, 58, 86, 62, 27], ⟨358, true, (3147/31250)⟩⟩, ⟨.polynomial 5, [62, 52, 61, 55, 11], ⟨136, true, (22039/200000)⟩⟩, ⟨.polynomial 6, [2, 45, 86, 70, 19], ⟨48, true, (19507/125000)⟩⟩, ⟨.polynomial 7, [97, 64, 87, 4, 20], ⟨13, true, (108747/1000000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (108747/1000000)⟩, ⟨48, true, (19507/125000)⟩, ⟨136, true, (22039/200000)⟩, ⟨358, true, (3147/31250)⟩, ⟨24, true, (210819/1000000)⟩, ⟨123, true, (21999/200000)⟩, ⟨37, true, (6473/50000)⟩, ⟨18, true, (125347/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 39, 69, 48, 10], ⟨127, true, (50503/500000)⟩⟩, ⟨.polynomial 9, [66, 45, 59, 52, 14], ⟨149, true, (22647/200000)⟩⟩, ⟨.polynomial 10, [67, 41, 61, 50, 12], ⟨137, true, (60213/500000)⟩⟩, ⟨.polynomial 11, [67, 82, 58, 4, 64, 84, 32], ⟨469, true, (118313/1000000)⟩⟩, ⟨.polynomial 12, [52, 56, 43, 65, 51, 57, 15], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 13, [76, 52, 72, 56, 75, 53, 26], ⟨578, true, (4943/50000)⟩⟩, ⟨.polynomial 14, [60, 4, 58, 54, 59, 53, 21], ⟨789, true, (11917/125000)⟩⟩, ⟨.polynomial 15, [81, 88, 95, 75, 105, 53, 42], ⟨168, true, (12253/100000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (12253/100000)⟩, ⟨789, true, (11917/125000)⟩, ⟨578, true, (4943/50000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨469, true, (118313/1000000)⟩, ⟨137, true, (60213/500000)⟩, ⟨149, true, (22647/200000)⟩, ⟨127, true, (50503/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 89, 97, 64, 100, 54, 39], ⟨568, true, (20839/200000)⟩⟩, ⟨.polynomial 17, [87, 49, 83, 64, 14, 5, 24], ⟨269, true, (16079/100000)⟩⟩, ⟨.polynomial 18, [103, 49, 98, 64, 10, 5, 25], ⟨78, true, (70431/500000)⟩⟩, ⟨.polynomial 19, [77, 49, 62, 64, 76, 53, 24], ⟨479, true, (49993/500000)⟩⟩, ⟨.polynomial 20, [99, 92, 0], ⟨49, true, (142993/500000)⟩⟩, ⟨.polynomial 21, [98, 2, 7], ⟨58, true, (166361/500000)⟩⟩, ⟨.polynomial 22, [3, 94, 7], ⟨89, true, (164599/500000)⟩⟩, ⟨.polynomial 23, [83, 5, 51], ⟨289, true, (34679/100000)⟩⟩]
def state2 : List Endpoint := [⟨289, true, (34679/100000)⟩, ⟨89, true, (164599/500000)⟩, ⟨58, true, (166361/500000)⟩, ⟨49, true, (142993/500000)⟩, ⟨479, true, (49993/500000)⟩, ⟨78, true, (70431/500000)⟩, ⟨269, true, (16079/100000)⟩, ⟨568, true, (20839/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [31, 13, 64], ⟨347, false, (662277/1000000)⟩⟩, ⟨.polynomial 25, [81, 72, 13], ⟨349, true, (304313/1000000)⟩⟩, ⟨.polynomial 26, [20, 74, 10], ⟨138, true, (13029/40000)⟩⟩, ⟨.polynomial 27, [67, 14, 58], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 28, [108, 47], ⟨15, true, (103811/1000000)⟩⟩, ⟨.polynomial 29, [84, 37], ⟨357, true, (152697/1000000)⟩⟩, ⟨.polynomial 30, [2, 30], ⟨489, true, (97267/1000000)⟩⟩, ⟨.polynomial 31, [101], ⟨123, true, (279/1000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨489, true, (97267/1000000)⟩, ⟨357, true, (152697/1000000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (13029/40000)⟩, ⟨349, true, (304313/1000000)⟩, ⟨347, false, (662277/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [89], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [59, 96, 110, 121, 26, 97, 75], ⟨478, true, (15821/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,5, false⟩, [59, 94, 107, 123, 60, 50], ⟨56, false, (10954/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [60, 95, 108, 124, 59, 50], ⟨69, false, (13401/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [61, 96, 109, 125, 122, 45], ⟨269, false, (71667/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 97, 110, 126, 118, 104, 79], ⟨456, true, (136453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [63, 98, 111, 127, 15, 14], ⟨689, true, (27473/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [60, 87, 112, 122, 119, 96, 11], ⟨146, true, (70209/200000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (70209/200000)⟩, ⟨689, true, (27473/250000)⟩, ⟨456, true, (136453/1000000)⟩, ⟨269, false, (71667/125000)⟩, ⟨69, false, (13401/20000)⟩, ⟨56, false, (10954/15625)⟩, ⟨478, true, (15821/125000)⟩, ⟨145, false, (153/500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, true, (70209/200000)⟩, ⟨689, true, (27473/250000)⟩, ⟨456, true, (136453/1000000)⟩, ⟨269, false, (71667/125000)⟩, ⟨69, false, (13401/20000)⟩, ⟨56, false, (10954/15625)⟩, ⟨478, true, (15821/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (97267/1000000)⟩, ⟨357, true, (152697/1000000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (13029/40000)⟩, ⟨349, true, (304313/1000000)⟩, ⟨347, false, (662277/1000000)⟩, ⟨58, true, (166361/500000)⟩, ⟨49, true, (142993/500000)⟩, ⟨78, true, (70431/500000)⟩, ⟨568, true, (20839/200000)⟩, ⟨168, true, (12253/100000)⟩, ⟨789, true, (11917/125000)⟩, ⟨137, true, (60213/500000)⟩, ⟨149, true, (22647/200000)⟩, ⟨127, true, (50503/500000)⟩, ⟨13, true, (108747/1000000)⟩, ⟨358, true, (3147/31250)⟩, ⟨37, true, (6473/50000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨148, false, (375703/500000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨125, false, (825705167699/1000000000000)⟩, ⟨248, false, (65519221873/100000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨58, false, (218148295493/250000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨14, false, (726279/1000000)⟩, ⟨39, false, (12989235149/15625000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (104817919257/125000000000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124297/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨34, true, (89367700699/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 23, 24, 25, 29, 30, 31, 32, 35, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 65, 67, 69, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 85, 87, 88, 89, 92, 94, 95, 96, 97, 100, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 127, 130, 131, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [47, 66, 83, 92, 88, 70, 6], ⟨467, true, (6469/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [48, 67, 84, 93, 18, 15, 10], ⟨469, true, (81421/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 68, 85, 94, 88, 24, 55], ⟨167, true, (12193/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [49, 67, 85, 30, 19, 29, 58], ⟨578, true, (120679/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [49, 64, 90, 92, 87, 63, 24], ⟨678, true, (96781/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 61, 89, 92, 90, 62, 59], ⟨179, true, (58837/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [49, 2, 24, 93, 53, 38], ⟨378, false, (485643/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 59, 89, 91, 97, 9, 68], ⟨457, true, (124847/1000000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (124847/1000000)⟩, ⟨378, false, (485643/1000000)⟩, ⟨179, true, (58837/500000)⟩, ⟨678, true, (96781/1000000)⟩, ⟨578, true, (120679/1000000)⟩, ⟨167, true, (12193/125000)⟩, ⟨469, true, (81421/500000)⟩, ⟨467, true, (6469/50000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 60, 90, 92, 24, 27, 63], ⟨578, true, (63913/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 80, 85, 89, 106, 102, 99], ⟨56, true, (315581/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 81, 86, 90, 84, 20, 2], ⟨567, true, (52997/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [51, 70, 84, 87, 107, 100, 39], ⟨16, true, (15499/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [51, 70, 36, 86, 87, 74, 24], ⟨478, true, (13713/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [48, 73, 35, 83, 21, 90], ⟨127, true, (103491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [29, 13, 81, 85, 22, 91, 0], ⟨126, true, (99333/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [30, 14, 82, 86, 87, 37], ⟨136, true, (22873/200000)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (22873/200000)⟩, ⟨126, true, (99333/500000)⟩, ⟨127, true, (103491/1000000)⟩, ⟨478, true, (13713/100000)⟩, ⟨16, true, (15499/125000)⟩, ⟨567, true, (52997/500000)⟩, ⟨56, true, (315581/1000000)⟩, ⟨578, true, (63913/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [49, 74, 38, 26, 114, 113, 112], ⟨27, true, (118563/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [10, 12, 83, 84, 115, 0, 112], ⟨26, true, (66757/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [49, 71, 5, 78, 53, 87], ⟨347, false, (25897/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [50, 72, 6, 79, 91, 32], ⟨137, true, (126209/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [50, 73, 11, 78, 117, 116, 115], ⟨27, true, (67477/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 74, 12, 79, 114, 46, 112], ⟨37, true, (35243/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [52, 75, 13, 80, 12, 10, 105], ⟨67, true, (61453/500000)⟩⟩, ⟨.polynomial 33, [2, 110, 97], ⟨25, true, (160477/500000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (160477/500000)⟩, ⟨67, true, (61453/500000)⟩, ⟨37, true, (35243/200000)⟩, ⟨27, true, (67477/500000)⟩, ⟨137, true, (126209/1000000)⟩, ⟨347, false, (25897/40000)⟩, ⟨26, true, (66757/500000)⟩, ⟨27, true, (118563/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨25, true, (160477/500000)⟩, ⟨67, true, (61453/500000)⟩, ⟨37, true, (35243/200000)⟩, ⟨27, true, (67477/500000)⟩, ⟨137, true, (126209/1000000)⟩, ⟨347, false, (25897/40000)⟩, ⟨26, true, (66757/500000)⟩, ⟨136, true, (22873/200000)⟩, ⟨126, true, (99333/500000)⟩, ⟨478, true, (13713/100000)⟩, ⟨567, true, (52997/500000)⟩, ⟨578, true, (63913/500000)⟩, ⟨457, true, (124847/1000000)⟩, ⟨179, true, (58837/500000)⟩, ⟨678, true, (96781/1000000)⟩, ⟨167, true, (12193/125000)⟩, ⟨469, true, (81421/500000)⟩, ⟨467, true, (6469/50000)⟩, ⟨146, true, (70209/200000)⟩, ⟨689, true, (27473/250000)⟩, ⟨456, true, (136453/1000000)⟩, ⟨269, false, (71667/125000)⟩, ⟨69, false, (13401/20000)⟩, ⟨56, false, (10954/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨78, true, (70431/500000)⟩, ⟨168, true, (12253/100000)⟩, ⟨789, true, (11917/125000)⟩, ⟨149, true, (22647/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨148, false, (375703/500000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨125, false, (825705167699/1000000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨14, false, (726279/1000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (104817919257/125000000000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124297/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨34, true, (89367700699/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 35, 42, 44, 45, 47, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 117, 118, 120, 122] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 34, [6, 78, 68], ⟨28, true, (159757/500000)⟩⟩, ⟨.polynomial 35, [3, 78, 61], ⟨39, true, (72443/200000)⟩⟩, ⟨.polynomial 36, [84, 83, 14], ⟨45, true, (310847/1000000)⟩⟩, ⟨.polynomial 37, [84, 30, 14], ⟨58, true, (45211/125000)⟩⟩, ⟨.polynomial 38, [5, 81, 55], ⟨69, true, (154453/500000)⟩⟩, ⟨.polynomial 39, [13, 73, 33], ⟨128, true, (103549/250000)⟩⟩, ⟨.polynomial 40, [72, 69, 23], ⟨347, true, (15769/50000)⟩⟩, ⟨.polynomial 41, [73, 68, 23], ⟨349, true, (174421/500000)⟩⟩]
def state8 : List Endpoint := [⟨349, true, (174421/500000)⟩, ⟨347, true, (15769/50000)⟩, ⟨128, true, (103549/250000)⟩, ⟨69, true, (154453/500000)⟩, ⟨58, true, (45211/125000)⟩, ⟨45, true, (310847/1000000)⟩, ⟨39, true, (72443/200000)⟩, ⟨28, true, (159757/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [15, 70, 36], ⟨138, true, (65979/200000)⟩⟩, ⟨.polynomial 43, [13, 69, 22], ⟨139, true, (336883/1000000)⟩⟩, ⟨.polynomial 44, [73, 72, 24], ⟨378, true, (282781/1000000)⟩⟩, ⟨.polynomial 45, [73, 72, 30], ⟨389, true, (73973/250000)⟩⟩, ⟨.polynomial 46, [68, 21, 64], ⟨148, true, (32313/100000)⟩⟩, ⟨.polynomial 47, [67, 24, 65], ⟨158, true, (156913/500000)⟩⟩, ⟨.polynomial 48, [29, 27, 65], ⟨169, true, (154109/500000)⟩⟩, ⟨.polynomial 49, [67, 28, 44], ⟨189, true, (30601/100000)⟩⟩]
def state9 : List Endpoint := [⟨189, true, (30601/100000)⟩, ⟨169, true, (154109/500000)⟩, ⟨158, true, (156913/500000)⟩, ⟨148, true, (32313/100000)⟩, ⟨389, true, (73973/250000)⟩, ⟨378, true, (282781/1000000)⟩, ⟨139, true, (336883/1000000)⟩, ⟨138, true, (65979/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [83, 79, 82, 20, 21], ⟨136, true, (117819/1000000)⟩⟩, ⟨.polynomial 51, [75, 47, 74, 4, 41], ⟨489, true, (6631/50000)⟩⟩, ⟨.polynomial 52, [15, 71, 44, 75, 42], ⟨59, true, (126023/1000000)⟩⟩, ⟨.polynomial 53, [77, 72, 76, 5, 43], ⟨589, true, (123643/1000000)⟩⟩, ⟨.polynomial 7, [106, 87, 103, 45, 62], ⟨13, true, (5081/31250)⟩⟩, ⟨.polynomial 54, [107, 8, 104, 15, 63], ⟨18, true, (166279/1000000)⟩⟩, ⟨.polynomial 8, [94, 74, 16, 78, 55], ⟨127, true, (117739/1000000)⟩⟩, ⟨.polynomial 9, [90, 76, 13, 82, 58], ⟨149, true, (60723/500000)⟩⟩]
def state10 : List Endpoint := [⟨149, true, (60723/500000)⟩, ⟨127, true, (117739/1000000)⟩, ⟨18, true, (166279/1000000)⟩, ⟨13, true, (5081/31250)⟩, ⟨589, true, (123643/1000000)⟩, ⟨59, true, (126023/1000000)⟩, ⟨489, true, (6631/50000)⟩, ⟨136, true, (117819/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [91, 76, 15, 80, 57], ⟨137, true, (5069/40000)⟩⟩, ⟨.polynomial 55, [18, 6, 85, 22, 17, 106, 72], ⟨479, true, (923/8000)⟩⟩, ⟨.polynomial 56, [15, 7, 14, 107, 86, 22, 73], ⟨789, true, (110463/1000000)⟩⟩, ⟨.polynomial 57, [80, 109, 3, 108, 84, 107, 51], ⟨79, true, (93439/1000000)⟩⟩, ⟨.polynomial 58, [89, 27, 23, 102, 26, 96, 67], ⟨36, true, (52829/500000)⟩⟩, ⟨.polynomial 59, [57, 21, 13, 95, 14, 94, 66], ⟨689, true, (114041/1000000)⟩⟩, ⟨.polynomial 60, [103, 13, 50, 55, 101, 94, 67], ⟨256, true, (61971/500000)⟩⟩, ⟨.polynomial 61, [117, 86, 9, 102, 30, 49, 71], ⟨46, true, (6537/40000)⟩⟩]
def state11 : List Endpoint := [⟨46, true, (6537/40000)⟩, ⟨256, true, (61971/500000)⟩, ⟨689, true, (114041/1000000)⟩, ⟨36, true, (52829/500000)⟩, ⟨79, true, (93439/1000000)⟩, ⟨789, true, (110463/1000000)⟩, ⟨479, true, (923/8000)⟩, ⟨137, true, (5069/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [105, 110, 29, 100, 32, 87, 82], ⟨568, true, (108647/1000000)⟩⟩, ⟨.polynomial 63, [100, 111, 116, 95, 12, 88, 81], ⟨168, true, (15743/125000)⟩⟩, ⟨.polynomial 17, [110, 19, 106, 95, 59, 50, 71], ⟨269, true, (2589/12500)⟩⟩, ⟨.polynomial 18, [120, 87, 118, 24, 14, 44, 72], ⟨78, true, (76759/500000)⟩⟩, ⟨.polynomial 64, [7, 4, 102], ⟨34, true, (362083/1000000)⟩⟩, ⟨.polynomial 65, [8, 115, 99], ⟨38, true, (145829/500000)⟩⟩, ⟨.polynomial 20, [120, 10, 12], ⟨49, true, (150907/500000)⟩⟩, ⟨.polynomial 21, [120, 3, 50], ⟨58, true, (46793/125000)⟩⟩]
def state12 : List Endpoint := [⟨58, true, (46793/125000)⟩, ⟨49, true, (150907/500000)⟩, ⟨38, true, (145829/500000)⟩, ⟨34, true, (362083/1000000)⟩, ⟨78, true, (76759/500000)⟩, ⟨269, true, (2589/12500)⟩, ⟨168, true, (15743/125000)⟩, ⟨568, true, (108647/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨58, true, (46793/125000)⟩, ⟨49, true, (150907/500000)⟩, ⟨38, true, (145829/500000)⟩, ⟨34, true, (362083/1000000)⟩, ⟨78, true, (76759/500000)⟩, ⟨269, true, (2589/12500)⟩, ⟨168, true, (15743/125000)⟩, ⟨568, true, (108647/1000000)⟩, ⟨256, true, (61971/500000)⟩, ⟨689, true, (114041/1000000)⟩, ⟨36, true, (52829/500000)⟩, ⟨79, true, (93439/1000000)⟩, ⟨789, true, (110463/1000000)⟩, ⟨137, true, (5069/40000)⟩, ⟨149, true, (60723/500000)⟩, ⟨127, true, (117739/1000000)⟩, ⟨13, true, (5081/31250)⟩, ⟨589, true, (123643/1000000)⟩, ⟨489, true, (6631/50000)⟩, ⟨136, true, (117819/1000000)⟩, ⟨169, true, (154109/500000)⟩, ⟨148, true, (32313/100000)⟩, ⟨349, true, (174421/500000)⟩, ⟨347, true, (15769/50000)⟩, ⟨45, true, (310847/1000000)⟩, ⟨28, true, (159757/500000)⟩, ⟨25, true, (160477/500000)⟩, ⟨67, true, (61453/500000)⟩, ⟨37, true, (35243/200000)⟩, ⟨27, true, (67477/500000)⟩, ⟨347, false, (25897/40000)⟩, ⟨26, true, (66757/500000)⟩, ⟨478, true, (13713/100000)⟩, ⟨567, true, (52997/500000)⟩, ⟨269, false, (71667/125000)⟩, ⟨69, false, (13401/20000)⟩, ⟨56, false, (10954/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨148, false, (375703/500000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨125, false, (825705167699/1000000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨14, false, (726279/1000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124297/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 25, 27, 32, 33, 37, 39, 40, 41, 42, 43, 45, 46, 49, 50, 61, 62, 63, 64, 65, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [4, 11, 12], ⟨89, true, (17871/50000)⟩⟩, ⟨.polynomial 66, [9, 76, 8], ⟨258, true, (325589/1000000)⟩⟩, ⟨.polynomial 23, [77, 7, 11], ⟨289, true, (414161/1000000)⟩⟩, ⟨.polynomial 26, [22, 72, 9], ⟨138, true, (336763/1000000)⟩⟩, ⟨.polynomial 67, [24, 38], ⟨129, true, (67739/500000)⟩⟩, ⟨.polynomial 29, [28, 52], ⟨357, true, (2697/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 81, 90, 37, 30, 86, 71], ⟨456, true, (14163/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [64, 82, 91, 38, 7, 5], ⟨568, true, (22757/200000)⟩⟩]
def state13 : List Endpoint := [⟨568, true, (22757/200000)⟩, ⟨456, true, (14163/100000)⟩, ⟨357, true, (2697/15625)⟩, ⟨129, true, (67739/500000)⟩, ⟨138, true, (336763/1000000)⟩, ⟨289, true, (414161/1000000)⟩, ⟨258, true, (325589/1000000)⟩, ⟨89, true, (17871/50000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [65, 83, 92, 39, 7, 5], ⟨689, true, (15679/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [65, 3, 96, 37, 64, 52], ⟨378, false, (120501/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 79, 94, 20, 99, 84, 31], ⟨146, true, (356069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [66, 80, 95, 21, 99, 34, 43], ⟨467, true, (138153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [67, 81, 96, 22, 13, 34, 30], ⟨469, true, (614/3125)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 82, 97, 23, 99, 26, 72], ⟨167, true, (98587/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [68, 77, 100, 102, 98, 76, 20], ⟨678, true, (48609/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [51, 48, 42, 102, 100, 75, 35], ⟨179, true, (2431/20000)⟩⟩]
def state14 : List Endpoint := [⟨179, true, (2431/20000)⟩, ⟨678, true, (48609/500000)⟩, ⟨167, true, (98587/1000000)⟩, ⟨469, true, (614/3125)⟩, ⟨467, true, (138153/1000000)⟩, ⟨146, true, (356069/1000000)⟩, ⟨378, false, (120501/250000)⟩, ⟨689, true, (15679/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [51, 74, 27, 43, 40, 9, 80], ⟨457, true, (130017/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [52, 75, 28, 44, 17, 9, 34], ⟨578, true, (151757/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [70, 91, 96, 100, 44, 108, 42], ⟨56, true, (172171/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [71, 92, 97, 101, 95, 13, 2], ⟨567, true, (54777/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [70, 81, 35, 96, 97, 85, 41], ⟨478, true, (139869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [51, 9, 91, 94, 37, 110, 107], ⟨16, true, (16821/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [52, 10, 92, 95, 96, 35], ⟨136, true, (117893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [68, 10, 91, 96, 61, 102, 18], ⟨126, true, (215303/1000000)⟩⟩]
def state15 : List Endpoint := [⟨126, true, (215303/1000000)⟩, ⟨136, true, (117893/1000000)⟩, ⟨16, true, (16821/125000)⟩, ⟨478, true, (139869/1000000)⟩, ⟨567, true, (54777/500000)⟩, ⟨56, true, (172171/500000)⟩, ⟨578, true, (151757/1000000)⟩, ⟨457, true, (130017/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [14, 9, 93, 94, 116, 53, 49], ⟨26, true, (144799/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [67, 84, 4, 88, 99, 21], ⟨137, true, (5103/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [67, 85, 8, 87, 52, 117, 51], ⟨27, true, (72127/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [68, 86, 9, 88, 117, 43, 29], ⟨37, true, (109671/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [69, 87, 10, 89, 9, 6, 112], ⟨67, true, (32249/250000)⟩⟩, ⟨.polynomial 68, [54, 77], ⟨29, true, (51813/500000)⟩⟩, ⟨.polynomial 33, [3, 117, 106], ⟨25, true, (165127/500000)⟩⟩, ⟨.polynomial 34, [6, 115, 106], ⟨28, true, (330799/1000000)⟩⟩]
def state16 : List Endpoint := [⟨28, true, (330799/1000000)⟩, ⟨25, true, (165127/500000)⟩, ⟨29, true, (51813/500000)⟩, ⟨67, true, (32249/250000)⟩, ⟨37, true, (109671/500000)⟩, ⟨27, true, (72127/500000)⟩, ⟨137, true, (5103/40000)⟩, ⟨26, true, (144799/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨28, true, (330799/1000000)⟩, ⟨25, true, (165127/500000)⟩, ⟨29, true, (51813/500000)⟩, ⟨67, true, (32249/250000)⟩, ⟨37, true, (109671/500000)⟩, ⟨27, true, (72127/500000)⟩, ⟨137, true, (5103/40000)⟩, ⟨26, true, (144799/1000000)⟩, ⟨126, true, (215303/1000000)⟩, ⟨136, true, (117893/1000000)⟩, ⟨478, true, (139869/1000000)⟩, ⟨567, true, (54777/500000)⟩, ⟨578, true, (151757/1000000)⟩, ⟨457, true, (130017/1000000)⟩, ⟨179, true, (2431/20000)⟩, ⟨678, true, (48609/500000)⟩, ⟨167, true, (98587/1000000)⟩, ⟨469, true, (614/3125)⟩, ⟨467, true, (138153/1000000)⟩, ⟨146, true, (356069/1000000)⟩, ⟨689, true, (15679/125000)⟩, ⟨568, true, (22757/200000)⟩, ⟨456, true, (14163/100000)⟩, ⟨89, true, (17871/50000)⟩, ⟨34, true, (362083/1000000)⟩, ⟨78, true, (76759/500000)⟩, ⟨269, true, (2589/12500)⟩, ⟨168, true, (15743/125000)⟩, ⟨256, true, (61971/500000)⟩, ⟨79, true, (93439/1000000)⟩, ⟨149, true, (60723/500000)⟩, ⟨13, true, (5081/31250)⟩, ⟨347, false, (25897/40000)⟩, ⟨269, false, (71667/125000)⟩, ⟨69, false, (13401/20000)⟩, ⟨56, false, (10954/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨148, false, (375703/500000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨125, false, (825705167699/1000000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124297/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 31, 35, 36, 37, 38, 40, 43, 46, 48, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [4, 29, 65], ⟨39, true, (405781/1000000)⟩⟩, ⟨.polynomial 36, [87, 86, 14], ⟨45, true, (316017/1000000)⟩⟩, ⟨.polynomial 37, [87, 27, 14], ⟨58, true, (15931/40000)⟩⟩, ⟨.polynomial 38, [6, 32, 59], ⟨69, true, (63087/200000)⟩⟩, ⟨.polynomial 69, [32, 77, 25], ⟨258, true, (330727/1000000)⟩⟩, ⟨.polynomial 39, [13, 78, 32], ⟨128, true, (434247/1000000)⟩⟩, ⟨.polynomial 70, [79, 32, 26], ⟨289, true, (26597/62500)⟩⟩, ⟨.polynomial 40, [78, 75, 25], ⟨347, true, (324153/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (324153/1000000)⟩, ⟨289, true, (26597/62500)⟩, ⟨128, true, (434247/1000000)⟩, ⟨258, true, (330727/1000000)⟩, ⟨69, true, (63087/200000)⟩, ⟨58, true, (15931/40000)⟩, ⟨45, true, (316017/1000000)⟩, ⟨39, true, (405781/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [79, 74, 25], ⟨349, true, (4781/12500)⟩⟩, ⟨.polynomial 42, [18, 76, 36], ⟨138, true, (336837/1000000)⟩⟩, ⟨.polynomial 43, [16, 75, 24], ⟨139, true, (2737/8000)⟩⟩, ⟨.polynomial 44, [79, 78, 26], ⟨378, true, (141609/500000)⟩⟩, ⟨.polynomial 45, [79, 78, 32], ⟨389, true, (38929/125000)⟩⟩, ⟨.polynomial 46, [74, 23, 70], ⟨148, true, (325869/1000000)⟩⟩, ⟨.polynomial 47, [73, 26, 71], ⟨158, true, (337757/1000000)⟩⟩, ⟨.polynomial 48, [31, 29, 71], ⟨169, true, (313137/1000000)⟩⟩]
def state18 : List Endpoint := [⟨169, true, (313137/1000000)⟩, ⟨158, true, (337757/1000000)⟩, ⟨148, true, (325869/1000000)⟩, ⟨389, true, (38929/125000)⟩, ⟨378, true, (141609/500000)⟩, ⟨139, true, (2737/8000)⟩, ⟨138, true, (336837/1000000)⟩, ⟨349, true, (4781/12500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 50, [88, 84, 87, 22, 48], ⟨136, true, (23603/200000)⟩⟩, ⟨.polynomial 51, [80, 47, 79, 3, 53], ⟨489, true, (33987/250000)⟩⟩, ⟨.polynomial 52, [16, 76, 56, 80, 54], ⟨59, true, (63797/500000)⟩⟩, ⟨.polynomial 53, [82, 77, 81, 4, 55], ⟨589, true, (32729/250000)⟩⟩, ⟨.polynomial 54, [109, 6, 107, 14, 70], ⟨18, true, (172959/1000000)⟩⟩, ⟨.polynomial 8, [98, 78, 15, 82, 62], ⟨127, true, (120221/1000000)⟩⟩, ⟨.polynomial 9, [94, 80, 11, 86, 65], ⟨149, true, (122189/1000000)⟩⟩, ⟨.polynomial 10, [95, 80, 13, 84, 64], ⟨137, true, (3987/31250)⟩⟩]
def state19 : List Endpoint := [⟨137, true, (3987/31250)⟩, ⟨149, true, (122189/1000000)⟩, ⟨127, true, (120221/1000000)⟩, ⟨18, true, (172959/1000000)⟩, ⟨589, true, (32729/250000)⟩, ⟨59, true, (63797/500000)⟩, ⟨489, true, (33987/250000)⟩, ⟨136, true, (23603/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 71, [21, 97, 106, 19, 79], ⟨568, true, (118511/1000000)⟩⟩, ⟨.polynomial 72, [107, 18, 48, 98, 80], ⟨689, true, (31821/250000)⟩⟩, ⟨.polynomial 55, [18, 7, 91, 24, 17, 111, 80], ⟨479, true, (121337/1000000)⟩⟩, ⟨.polynomial 56, [15, 8, 14, 112, 92, 24, 81], ⟨789, true, (58283/500000)⟩⟩, ⟨.polynomial 57, [86, 114, 5, 113, 90, 112, 64], ⟨79, true, (18733/200000)⟩⟩, ⟨.polynomial 58, [95, 29, 25, 108, 28, 102, 76], ⟨36, true, (28051/250000)⟩⟩, ⟨.polynomial 60, [108, 13, 52, 67, 106, 99, 75], ⟨256, true, (12563/100000)⟩⟩, ⟨.polynomial 61, [120, 91, 10, 107, 31, 50, 79], ⟨46, true, (85457/500000)⟩⟩]
def state20 : List Endpoint := [⟨46, true, (85457/500000)⟩, ⟨256, true, (12563/100000)⟩, ⟨36, true, (28051/250000)⟩, ⟨79, true, (18733/200000)⟩, ⟨789, true, (58283/500000)⟩, ⟨479, true, (121337/1000000)⟩, ⟨689, true, (31821/250000)⟩, ⟨568, true, (118511/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 17, [113, 16, 109, 98, 69, 49, 77], ⟨269, true, (54851/250000)⟩⟩, ⟨.polynomial 18, [57, 90, 120, 21, 64, 43, 78], ⟨78, true, (4833/31250)⟩⟩, ⟨.polynomial 64, [4, 2, 105], ⟨34, true, (188059/500000)⟩⟩, ⟨.polynomial 65, [5, 117, 102], ⟨38, true, (74551/250000)⟩⟩, ⟨.polynomial 20, [122, 7, 9], ⟨49, true, (154001/500000)⟩⟩, ⟨.polynomial 21, [122, 3, 49], ⟨58, true, (399413/1000000)⟩⟩, ⟨.polynomial 73, [41, 9, 94], ⟨69, true, (315661/1000000)⟩⟩, ⟨.polynomial 22, [5, 10, 11], ⟨89, true, (364887/1000000)⟩⟩]
def state21 : List Endpoint := [⟨89, true, (364887/1000000)⟩, ⟨69, true, (315661/1000000)⟩, ⟨58, true, (399413/1000000)⟩, ⟨49, true, (154001/500000)⟩, ⟨38, true, (74551/250000)⟩, ⟨34, true, (188059/500000)⟩, ⟨78, true, (4833/31250)⟩, ⟨269, true, (54851/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨89, true, (364887/1000000)⟩, ⟨69, true, (315661/1000000)⟩, ⟨58, true, (399413/1000000)⟩, ⟨49, true, (154001/500000)⟩, ⟨38, true, (74551/250000)⟩, ⟨34, true, (188059/500000)⟩, ⟨78, true, (4833/31250)⟩, ⟨269, true, (54851/250000)⟩, ⟨256, true, (12563/100000)⟩, ⟨36, true, (28051/250000)⟩, ⟨79, true, (18733/200000)⟩, ⟨789, true, (58283/500000)⟩, ⟨479, true, (121337/1000000)⟩, ⟨689, true, (31821/250000)⟩, ⟨568, true, (118511/1000000)⟩, ⟨137, true, (3987/31250)⟩, ⟨149, true, (122189/1000000)⟩, ⟨127, true, (120221/1000000)⟩, ⟨589, true, (32729/250000)⟩, ⟨489, true, (33987/250000)⟩, ⟨136, true, (23603/200000)⟩, ⟨169, true, (313137/1000000)⟩, ⟨148, true, (325869/1000000)⟩, ⟨349, true, (4781/12500)⟩, ⟨347, true, (324153/1000000)⟩, ⟨45, true, (316017/1000000)⟩, ⟨28, true, (330799/1000000)⟩, ⟨25, true, (165127/500000)⟩, ⟨29, true, (51813/500000)⟩, ⟨67, true, (32249/250000)⟩, ⟨37, true, (109671/500000)⟩, ⟨27, true, (72127/500000)⟩, ⟨26, true, (144799/1000000)⟩, ⟨478, true, (139869/1000000)⟩, ⟨567, true, (54777/500000)⟩, ⟨168, true, (15743/125000)⟩, ⟨13, true, (5081/31250)⟩, ⟨347, false, (25897/40000)⟩, ⟨269, false, (71667/125000)⟩, ⟨69, false, (13401/20000)⟩, ⟨56, false, (10954/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨148, false, (375703/500000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨125, false, (825705167699/1000000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124297/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 26, 31, 32, 38, 40, 41, 42, 43, 44, 45, 47, 50, 51, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [8, 78, 14], ⟨258, true, (337141/1000000)⟩⟩, ⟨.polynomial 23, [79, 8, 14], ⟨289, true, (54961/125000)⟩⟩, ⟨.polynomial 26, [22, 74, 37], ⟨138, true, (336959/1000000)⟩⟩, ⟨.polynomial 67, [24, 41], ⟨129, true, (3441/25000)⟩⟩, ⟨.polynomial 29, [28, 55], ⟨357, true, (17741/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [65, 83, 92, 37, 33, 57], ⟨269, false, (571609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 84, 93, 38, 31, 89, 74], ⟨456, true, (14247/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [67, 85, 94, 39, 9, 6], ⟨568, true, (59869/500000)⟩⟩]
def state22 : List Endpoint := [⟨568, true, (59869/500000)⟩, ⟨456, true, (14247/100000)⟩, ⟨269, false, (571609/1000000)⟩, ⟨357, true, (17741/100000)⟩, ⟨129, true, (3441/25000)⟩, ⟨138, true, (336959/1000000)⟩, ⟨289, true, (54961/125000)⟩, ⟨258, true, (337141/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [68, 86, 95, 40, 8, 6], ⟨689, true, (32699/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [68, 4, 99, 39, 67, 56], ⟨378, false, (477181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 82, 97, 19, 102, 87, 32], ⟨146, true, (357131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [69, 83, 98, 20, 102, 35, 44], ⟨467, true, (140669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [70, 84, 99, 21, 15, 35, 31], ⟨469, true, (25663/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [71, 85, 100, 22, 102, 28, 75], ⟨167, true, (9873/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [71, 26, 24, 105, 101, 79, 5], ⟨678, true, (24347/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [55, 49, 44, 105, 103, 78, 36], ⟨179, true, (61101/500000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (61101/500000)⟩, ⟨678, true, (24347/250000)⟩, ⟨167, true, (9873/100000)⟩, ⟨469, true, (25663/125000)⟩, ⟨467, true, (140669/1000000)⟩, ⟨146, true, (357131/1000000)⟩, ⟨378, false, (477181/1000000)⟩, ⟨689, true, (32699/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [55, 77, 26, 45, 41, 9, 83], ⟨457, true, (130869/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [56, 78, 27, 46, 19, 9, 35], ⟨578, true, (160707/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 94, 99, 103, 97, 13, 1], ⟨567, true, (27589/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [73, 83, 36, 98, 99, 87, 41], ⟨478, true, (140177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [57, 8, 93, 96, 56, 112, 109], ⟨16, true, (67419/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [70, 8, 92, 97, 63, 103, 17], ⟨126, true, (109111/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 7, 94, 95, 117, 53, 48], ⟨26, true, (74667/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [69, 85, 3, 89, 100, 20], ⟨137, true, (127599/1000000)⟩⟩]
def state24 : List Endpoint := [⟨137, true, (127599/1000000)⟩, ⟨26, true, (74667/500000)⟩, ⟨126, true, (109111/500000)⟩, ⟨16, true, (67419/500000)⟩, ⟨478, true, (140177/1000000)⟩, ⟨567, true, (27589/250000)⟩, ⟨578, true, (160707/1000000)⟩, ⟨457, true, (130869/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨137, true, (127599/1000000)⟩, ⟨26, true, (74667/500000)⟩, ⟨126, true, (109111/500000)⟩, ⟨16, true, (67419/500000)⟩, ⟨478, true, (140177/1000000)⟩, ⟨567, true, (27589/250000)⟩, ⟨578, true, (160707/1000000)⟩, ⟨457, true, (130869/1000000)⟩, ⟨179, true, (61101/500000)⟩, ⟨678, true, (24347/250000)⟩, ⟨167, true, (9873/100000)⟩, ⟨469, true, (25663/125000)⟩, ⟨467, true, (140669/1000000)⟩, ⟨146, true, (357131/1000000)⟩, ⟨689, true, (32699/250000)⟩, ⟨568, true, (59869/500000)⟩, ⟨456, true, (14247/100000)⟩, ⟨269, false, (571609/1000000)⟩, ⟨89, true, (364887/1000000)⟩, ⟨69, true, (315661/1000000)⟩, ⟨38, true, (74551/250000)⟩, ⟨34, true, (188059/500000)⟩, ⟨78, true, (4833/31250)⟩, ⟨269, true, (54851/250000)⟩, ⟨256, true, (12563/100000)⟩, ⟨79, true, (18733/200000)⟩, ⟨789, true, (58283/500000)⟩, ⟨149, true, (122189/1000000)⟩, ⟨28, true, (330799/1000000)⟩, ⟨25, true, (165127/500000)⟩, ⟨168, true, (15743/125000)⟩, ⟨13, true, (5081/31250)⟩, ⟨347, false, (25897/40000)⟩, ⟨69, false, (13401/20000)⟩, ⟨56, false, (10954/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨148, false, (375703/500000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124297/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 24, 25, 28, 29, 30, 31, 32, 34, 35, 40, 50, 51, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [39, 55, 6, 57, 29, 86, 28], ⟨27, true, (9161/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [40, 56, 7, 58, 86, 32, 21], ⟨37, true, (2751/12500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [40, 28, 10, 57, 5, 81, 21], ⟨67, true, (65039/500000)⟩⟩, ⟨.polynomial 68, [31, 49], ⟨29, true, (53643/500000)⟩⟩, ⟨.polynomial 33, [3, 86, 76], ⟨25, true, (10393/31250)⟩⟩, ⟨.polynomial 34, [6, 84, 76], ⟨28, true, (167667/500000)⟩⟩, ⟨.polynomial 35, [4, 31, 69], ⟨39, true, (81349/200000)⟩⟩, ⟨.polynomial 36, [90, 89, 14], ⟨45, true, (316869/1000000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (316869/1000000)⟩, ⟨39, true, (81349/200000)⟩, ⟨28, true, (167667/500000)⟩, ⟨25, true, (10393/31250)⟩, ⟨29, true, (53643/500000)⟩, ⟨67, true, (65039/500000)⟩, ⟨37, true, (2751/12500)⟩, ⟨27, true, (9161/62500)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [90, 30, 14], ⟨58, true, (408363/1000000)⟩⟩, ⟨.polynomial 38, [6, 34, 63], ⟨69, true, (316743/1000000)⟩⟩, ⟨.polynomial 69, [34, 81, 25], ⟨258, true, (5287/15625)⟩⟩, ⟨.polynomial 39, [13, 82, 41], ⟨128, true, (218583/500000)⟩⟩, ⟨.polynomial 70, [83, 35, 26], ⟨289, true, (277/625)⟩⟩, ⟨.polynomial 40, [82, 79, 25], ⟨347, true, (326669/1000000)⟩⟩, ⟨.polynomial 41, [83, 78, 25], ⟨349, true, (48913/125000)⟩⟩, ⟨.polynomial 43, [15, 78, 23], ⟨139, true, (342801/1000000)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (342801/1000000)⟩, ⟨349, true, (48913/125000)⟩, ⟨347, true, (326669/1000000)⟩, ⟨289, true, (277/625)⟩, ⟨128, true, (218583/500000)⟩, ⟨258, true, (5287/15625)⟩, ⟨69, true, (316743/1000000)⟩, ⟨58, true, (408363/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 44, [82, 81, 25], ⟨378, true, (70847/250000)⟩⟩, ⟨.polynomial 45, [82, 81, 31], ⟨389, true, (79199/250000)⟩⟩, ⟨.polynomial 46, [77, 22, 73], ⟨148, true, (326177/1000000)⟩⟩, ⟨.polynomial 47, [76, 25, 74], ⟨158, true, (346707/1000000)⟩⟩, ⟨.polynomial 48, [30, 28, 74], ⟨169, true, (78483/250000)⟩⟩, ⟨.polynomial 50, [91, 87, 90, 21, 53], ⟨136, true, (118019/1000000)⟩⟩, ⟨.polynomial 51, [83, 49, 82, 3, 57], ⟨489, true, (34067/250000)⟩⟩, ⟨.polynomial 52, [15, 79, 60, 83, 58], ⟨59, true, (127853/1000000)⟩⟩]
def state27 : List Endpoint := [⟨59, true, (127853/1000000)⟩, ⟨489, true, (34067/250000)⟩, ⟨136, true, (118019/1000000)⟩, ⟨169, true, (78483/250000)⟩, ⟨158, true, (346707/1000000)⟩, ⟨148, true, (326177/1000000)⟩, ⟨389, true, (79199/250000)⟩, ⟨378, true, (70847/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [85, 80, 84, 4, 59], ⟨589, true, (33409/250000)⟩⟩, ⟨.polynomial 54, [111, 6, 109, 13, 73], ⟨18, true, (173921/1000000)⟩⟩, ⟨.polynomial 9, [96, 82, 10, 88, 68], ⟨149, true, (24457/200000)⟩⟩, ⟨.polynomial 71, [18, 98, 106, 16, 80], ⟨568, true, (121393/1000000)⟩⟩, ⟨.polynomial 72, [107, 15, 46, 99, 81], ⟨689, true, (131367/1000000)⟩⟩, ⟨.polynomial 55, [15, 5, 92, 21, 14, 111, 81], ⟨479, true, (122827/1000000)⟩⟩, ⟨.polynomial 56, [13, 6, 12, 112, 93, 21, 82], ⟨789, true, (59157/500000)⟩⟩, ⟨.polynomial 57, [87, 114, 4, 113, 91, 112, 66], ⟨79, true, (46847/500000)⟩⟩]
def state28 : List Endpoint := [⟨79, true, (46847/500000)⟩, ⟨789, true, (59157/500000)⟩, ⟨479, true, (122827/1000000)⟩, ⟨689, true, (131367/1000000)⟩, ⟨568, true, (121393/1000000)⟩, ⟨149, true, (24457/200000)⟩, ⟨18, true, (173921/1000000)⟩, ⟨589, true, (33409/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 58, [96, 26, 22, 108, 25, 103, 78], ⟨36, true, (11293/100000)⟩⟩, ⟨.polynomial 60, [108, 11, 49, 69, 106, 100, 77], ⟨256, true, (125899/1000000)⟩⟩, ⟨.polynomial 61, [120, 92, 8, 107, 28, 47, 81], ⟨46, true, (34677/200000)⟩⟩, ⟨.polynomial 17, [113, 14, 109, 99, 71, 46, 79], ⟨269, true, (222469/1000000)⟩⟩, ⟨.polynomial 18, [57, 91, 120, 19, 67, 40, 80], ⟨78, true, (78129/500000)⟩⟩, ⟨.polynomial 64, [4, 2, 106], ⟨34, true, (75863/200000)⟩⟩, ⟨.polynomial 65, [5, 117, 103], ⟨38, true, (29893/100000)⟩⟩, ⟨.polynomial 20, [122, 7, 9], ⟨49, true, (309521/1000000)⟩⟩]
def state29 : List Endpoint := [⟨49, true, (309521/1000000)⟩, ⟨38, true, (29893/100000)⟩, ⟨34, true, (75863/200000)⟩, ⟨78, true, (78129/500000)⟩, ⟨269, true, (222469/1000000)⟩, ⟨46, true, (34677/200000)⟩, ⟨256, true, (125899/1000000)⟩, ⟨36, true, (11293/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨49, true, (309521/1000000)⟩, ⟨38, true, (29893/100000)⟩, ⟨34, true, (75863/200000)⟩, ⟨78, true, (78129/500000)⟩, ⟨269, true, (222469/1000000)⟩, ⟨256, true, (125899/1000000)⟩, ⟨36, true, (11293/100000)⟩, ⟨79, true, (46847/500000)⟩, ⟨789, true, (59157/500000)⟩, ⟨479, true, (122827/1000000)⟩, ⟨689, true, (131367/1000000)⟩, ⟨568, true, (121393/1000000)⟩, ⟨149, true, (24457/200000)⟩, ⟨589, true, (33409/250000)⟩, ⟨489, true, (34067/250000)⟩, ⟨136, true, (118019/1000000)⟩, ⟨169, true, (78483/250000)⟩, ⟨148, true, (326177/1000000)⟩, ⟨349, true, (48913/125000)⟩, ⟨347, true, (326669/1000000)⟩, ⟨45, true, (316869/1000000)⟩, ⟨28, true, (167667/500000)⟩, ⟨25, true, (10393/31250)⟩, ⟨29, true, (53643/500000)⟩, ⟨67, true, (65039/500000)⟩, ⟨37, true, (2751/12500)⟩, ⟨27, true, (9161/62500)⟩, ⟨137, true, (127599/1000000)⟩, ⟨26, true, (74667/500000)⟩, ⟨478, true, (140177/1000000)⟩, ⟨567, true, (27589/250000)⟩, ⟨578, true, (160707/1000000)⟩, ⟨269, false, (571609/1000000)⟩, ⟨168, true, (15743/125000)⟩, ⟨13, true, (5081/31250)⟩, ⟨347, false, (25897/40000)⟩, ⟨69, false, (13401/20000)⟩, ⟨56, false, (10954/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨148, false, (375703/500000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124297/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 25, 26, 32, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 57, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 21, [84, 3, 31], ⟨58, true, (81993/200000)⟩⟩, ⟨.polynomial 22, [4, 8, 9], ⟨89, true, (184133/500000)⟩⟩, ⟨.polynomial 66, [7, 75, 13], ⟨258, true, (85073/250000)⟩⟩, ⟨.polynomial 23, [76, 7, 13], ⟨289, true, (111709/250000)⟩⟩, ⟨.polynomial 26, [19, 71, 37], ⟨138, true, (336963/1000000)⟩⟩, ⟨.polynomial 67, [21, 37], ⟨129, true, (3463/25000)⟩⟩, ⟨.polynomial 29, [25, 53], ⟨357, true, (178787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [62, 80, 88, 35, 30, 55], ⟨269, false, (285507/500000)⟩⟩]
def state30 : List Endpoint := [⟨269, false, (285507/500000)⟩, ⟨357, true, (178787/1000000)⟩, ⟨129, true, (3463/25000)⟩, ⟨138, true, (336963/1000000)⟩, ⟨289, true, (111709/250000)⟩, ⟨258, true, (85073/250000)⟩, ⟨89, true, (184133/500000)⟩, ⟨58, true, (81993/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 81, 89, 36, 28, 85, 71], ⟨456, true, (142609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [64, 82, 90, 37, 8, 6], ⟨568, true, (60983/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [65, 83, 91, 38, 8, 6], ⟨689, true, (132507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [65, 4, 95, 36, 64, 54], ⟨378, false, (477099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 79, 93, 18, 98, 84, 29], ⟨146, true, (178627/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [66, 80, 94, 19, 98, 32, 42], ⟨467, true, (141209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [67, 81, 95, 20, 14, 32, 28], ⟨469, true, (3238/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 82, 96, 21, 98, 42, 72], ⟨167, true, (24683/250000)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (24683/250000)⟩, ⟨469, true, (3238/15625)⟩, ⟨467, true, (141209/1000000)⟩, ⟨146, true, (178627/500000)⟩, ⟨378, false, (477099/1000000)⟩, ⟨689, true, (132507/1000000)⟩, ⟨568, true, (60983/500000)⟩, ⟨456, true, (142609/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [68, 25, 23, 101, 97, 76, 5], ⟨678, true, (97587/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [54, 47, 41, 101, 99, 75, 33], ⟨179, true, (30577/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 74, 25, 42, 38, 9, 80], ⟨457, true, (2047/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [55, 75, 26, 43, 18, 9, 32], ⟨578, true, (41051/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 91, 95, 99, 42, 107, 40], ⟨56, true, (10947/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 92, 96, 100, 95, 14, 2], ⟨567, true, (110571/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [57, 8, 90, 93, 56, 108, 105], ⟨16, true, (8431/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [68, 8, 89, 94, 62, 99, 17], ⟨126, true, (27389/125000)⟩⟩]
def state32 : List Endpoint := [⟨126, true, (27389/125000)⟩, ⟨16, true, (8431/62500)⟩, ⟨567, true, (110571/1000000)⟩, ⟨56, true, (10947/31250)⟩, ⟨578, true, (41051/250000)⟩, ⟨457, true, (2047/15625)⟩, ⟨179, true, (30577/250000)⟩, ⟨678, true, (97587/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [68, 83, 51, 17, 94, 87, 41], ⟨478, true, (140577/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [13, 8, 92, 93, 114, 51, 46], ⟨26, true, (150681/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [68, 83, 1, 87, 98, 21], ⟨137, true, (319/2500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [68, 84, 7, 86, 49, 115, 48], ⟨27, true, (147349/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [69, 85, 8, 87, 115, 62, 29], ⟨37, true, (110081/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [70, 86, 9, 88, 8, 6, 110], ⟨67, true, (130361/1000000)⟩⟩, ⟨.polynomial 68, [51, 78], ⟨29, true, (108757/1000000)⟩⟩, ⟨.polynomial 33, [3, 115, 105], ⟨25, true, (333349/1000000)⟩⟩]
def state33 : List Endpoint := [⟨25, true, (333349/1000000)⟩, ⟨29, true, (108757/1000000)⟩, ⟨67, true, (130361/1000000)⟩, ⟨37, true, (110081/500000)⟩, ⟨27, true, (147349/1000000)⟩, ⟨137, true, (319/2500)⟩, ⟨26, true, (150681/1000000)⟩, ⟨478, true, (140577/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨25, true, (333349/1000000)⟩, ⟨29, true, (108757/1000000)⟩, ⟨67, true, (130361/1000000)⟩, ⟨37, true, (110081/500000)⟩, ⟨27, true, (147349/1000000)⟩, ⟨137, true, (319/2500)⟩, ⟨26, true, (150681/1000000)⟩, ⟨478, true, (140577/1000000)⟩, ⟨126, true, (27389/125000)⟩, ⟨567, true, (110571/1000000)⟩, ⟨578, true, (41051/250000)⟩, ⟨457, true, (2047/15625)⟩, ⟨179, true, (30577/250000)⟩, ⟨678, true, (97587/1000000)⟩, ⟨167, true, (24683/250000)⟩, ⟨469, true, (3238/15625)⟩, ⟨467, true, (141209/1000000)⟩, ⟨146, true, (178627/500000)⟩, ⟨689, true, (132507/1000000)⟩, ⟨568, true, (60983/500000)⟩, ⟨456, true, (142609/1000000)⟩, ⟨269, false, (285507/500000)⟩, ⟨89, true, (184133/500000)⟩, ⟨34, true, (75863/200000)⟩, ⟨78, true, (78129/500000)⟩, ⟨269, true, (222469/1000000)⟩, ⟨256, true, (125899/1000000)⟩, ⟨79, true, (46847/500000)⟩, ⟨149, true, (24457/200000)⟩, ⟨136, true, (118019/1000000)⟩, ⟨168, true, (15743/125000)⟩, ⟨13, true, (5081/31250)⟩, ⟨347, false, (25897/40000)⟩, ⟨69, false, (13401/20000)⟩, ⟨56, false, (10954/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124297/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 30, 34, 35, 36, 37, 39, 44, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 34, [6, 77, 69], ⟨28, true, (336681/1000000)⟩⟩, ⟨.polynomial 35, [4, 28, 62], ⟨39, true, (50857/125000)⟩⟩, ⟨.polynomial 36, [83, 82, 13], ⟨45, true, (19813/62500)⟩⟩, ⟨.polynomial 37, [83, 27, 13], ⟨58, true, (206731/500000)⟩⟩, ⟨.polynomial 38, [6, 31, 56], ⟨69, true, (63411/200000)⟩⟩, ⟨.polynomial 69, [31, 74, 24], ⟨258, true, (68173/200000)⟩⟩, ⟨.polynomial 39, [14, 75, 36], ⟨128, true, (54757/125000)⟩⟩, ⟨.polynomial 70, [76, 32, 25], ⟨289, true, (55997/125000)⟩⟩]
def state34 : List Endpoint := [⟨289, true, (55997/125000)⟩, ⟨128, true, (54757/125000)⟩, ⟨258, true, (68173/200000)⟩, ⟨69, true, (63411/200000)⟩, ⟨58, true, (206731/500000)⟩, ⟨45, true, (19813/62500)⟩, ⟨39, true, (50857/125000)⟩, ⟨28, true, (336681/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 40, [75, 72, 24], ⟨347, true, (327209/1000000)⟩⟩, ⟨.polynomial 41, [76, 71, 24], ⟨349, true, (24577/62500)⟩⟩, ⟨.polynomial 43, [15, 71, 22], ⟨139, true, (85727/250000)⟩⟩, ⟨.polynomial 44, [75, 74, 24], ⟨378, true, (283587/1000000)⟩⟩, ⟨.polynomial 45, [75, 74, 30], ⟨389, true, (318507/1000000)⟩⟩, ⟨.polynomial 46, [70, 20, 66], ⟨148, true, (326577/1000000)⟩⟩, ⟨.polynomial 47, [69, 24, 67], ⟨158, true, (87551/250000)⟩⟩, ⟨.polynomial 48, [29, 27, 67], ⟨169, true, (7851/25000)⟩⟩]
def state35 : List Endpoint := [⟨169, true, (7851/25000)⟩, ⟨158, true, (87551/250000)⟩, ⟨148, true, (326577/1000000)⟩, ⟨389, true, (318507/1000000)⟩, ⟨378, true, (283587/1000000)⟩, ⟨139, true, (85727/250000)⟩, ⟨349, true, (24577/62500)⟩, ⟨347, true, (327209/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [75, 44, 74, 2, 51], ⟨489, true, (68209/500000)⟩⟩, ⟨.polynomial 52, [14, 71, 54, 75, 52], ⟨59, true, (25579/200000)⟩⟩, ⟨.polynomial 53, [77, 72, 76, 3, 53], ⟨589, true, (134699/1000000)⟩⟩, ⟨.polynomial 54, [103, 5, 101, 12, 65], ⟨18, true, (174247/1000000)⟩⟩, ⟨.polynomial 9, [88, 74, 9, 80, 60], ⟨149, true, (1223/10000)⟩⟩, ⟨.polynomial 71, [17, 90, 98, 15, 72], ⟨568, true, (30657/250000)⟩⟩, ⟨.polynomial 72, [99, 14, 44, 91, 73], ⟨689, true, (132693/1000000)⟩⟩, ⟨.polynomial 55, [14, 5, 84, 20, 13, 103, 73], ⟨479, true, (123141/1000000)⟩⟩]
def state36 : List Endpoint := [⟨479, true, (123141/1000000)⟩, ⟨689, true, (132693/1000000)⟩, ⟨568, true, (30657/250000)⟩, ⟨149, true, (1223/10000)⟩, ⟨18, true, (174247/1000000)⟩, ⟨589, true, (134699/1000000)⟩, ⟨59, true, (25579/200000)⟩, ⟨489, true, (68209/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 56, [12, 6, 11, 104, 85, 20, 74], ⟨789, true, (2977/25000)⟩⟩, ⟨.polynomial 57, [79, 106, 4, 105, 83, 104, 60], ⟨79, true, (93699/1000000)⟩⟩, ⟨.polynomial 58, [88, 25, 21, 100, 24, 95, 70], ⟨36, true, (113119/1000000)⟩⟩, ⟨.polynomial 60, [100, 56, 47, 63, 98, 92, 69], ⟨256, true, (125943/1000000)⟩⟩, ⟨.polynomial 61, [112, 84, 8, 99, 27, 45, 73], ⟨46, true, (5439/31250)⟩⟩, ⟨.polynomial 17, [105, 13, 101, 91, 65, 44, 71], ⟨269, true, (223117/1000000)⟩⟩, ⟨.polynomial 18, [53, 83, 112, 18, 61, 37, 72], ⟨78, true, (31347/200000)⟩⟩, ⟨.polynomial 64, [4, 2, 98], ⟨34, true, (380167/1000000)⟩⟩]
def state37 : List Endpoint := [⟨34, true, (380167/1000000)⟩, ⟨78, true, (31347/200000)⟩, ⟨269, true, (223117/1000000)⟩, ⟨46, true, (5439/31250)⟩, ⟨256, true, (125943/1000000)⟩, ⟨36, true, (113119/1000000)⟩, ⟨79, true, (93699/1000000)⟩, ⟨789, true, (2977/25000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 65, [5, 109, 95], ⟨38, true, (299119/1000000)⟩⟩, ⟨.polynomial 20, [114, 7, 9], ⟨49, true, (3873/12500)⟩⟩, ⟨.polynomial 21, [114, 3, 44], ⟨58, true, (413939/1000000)⟩⟩, ⟨.polynomial 22, [4, 9, 10], ⟨89, true, (184757/500000)⟩⟩, ⟨.polynomial 66, [8, 105, 14], ⟨258, true, (341571/1000000)⟩⟩, ⟨.polynomial 23, [106, 7, 14], ⟨289, true, (44881/100000)⟩⟩, ⟨.polynomial 67, [22, 59], ⟨129, true, (111/800)⟩⟩, ⟨.polynomial 29, [30, 82], ⟨357, true, (89541/500000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (89541/500000)⟩, ⟨129, true, (111/800)⟩, ⟨289, true, (44881/100000)⟩, ⟨258, true, (341571/1000000)⟩, ⟨89, true, (184757/500000)⟩, ⟨58, true, (413939/1000000)⟩, ⟨49, true, (3873/12500)⟩, ⟨38, true, (299119/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨357, true, (89541/500000)⟩, ⟨129, true, (111/800)⟩, ⟨289, true, (44881/100000)⟩, ⟨258, true, (341571/1000000)⟩, ⟨89, true, (184757/500000)⟩, ⟨58, true, (413939/1000000)⟩, ⟨49, true, (3873/12500)⟩, ⟨38, true, (299119/1000000)⟩, ⟨34, true, (380167/1000000)⟩, ⟨78, true, (31347/200000)⟩, ⟨269, true, (223117/1000000)⟩, ⟨256, true, (125943/1000000)⟩, ⟨36, true, (113119/1000000)⟩, ⟨79, true, (93699/1000000)⟩, ⟨479, true, (123141/1000000)⟩, ⟨149, true, (1223/10000)⟩, ⟨589, true, (134699/1000000)⟩, ⟨489, true, (68209/500000)⟩, ⟨169, true, (7851/25000)⟩, ⟨148, true, (326577/1000000)⟩, ⟨349, true, (24577/62500)⟩, ⟨347, true, (327209/1000000)⟩, ⟨45, true, (19813/62500)⟩, ⟨28, true, (336681/1000000)⟩, ⟨25, true, (333349/1000000)⟩, ⟨29, true, (108757/1000000)⟩, ⟨67, true, (130361/1000000)⟩, ⟨37, true, (110081/500000)⟩, ⟨27, true, (147349/1000000)⟩, ⟨137, true, (319/2500)⟩, ⟨26, true, (150681/1000000)⟩, ⟨478, true, (140577/1000000)⟩, ⟨567, true, (110571/1000000)⟩, ⟨167, true, (24683/250000)⟩, ⟨136, true, (118019/1000000)⟩, ⟨168, true, (15743/125000)⟩, ⟨13, true, (5081/31250)⟩, ⟨347, false, (25897/40000)⟩, ⟨69, false, (13401/20000)⟩, ⟨56, false, (10954/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124297/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 19, 21, 23, 24, 26, 30, 31, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [56, 74, 82, 30, 25, 49], ⟨269, false, (22831/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [57, 75, 83, 31, 23, 79, 65], ⟨456, true, (142631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [58, 76, 84, 32, 7, 5], ⟨568, true, (6141/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [59, 77, 85, 33, 7, 5], ⟨689, true, (133031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [59, 4, 89, 31, 58, 48], ⟨378, false, (477089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [59, 73, 87, 17, 92, 78, 24], ⟨146, true, (7147/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [60, 74, 88, 18, 92, 27, 37], ⟨467, true, (28279/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [61, 75, 89, 19, 13, 27, 24], ⟨469, true, (25963/125000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (25963/125000)⟩, ⟨467, true, (28279/200000)⟩, ⟨146, true, (7147/20000)⟩, ⟨378, false, (477089/1000000)⟩, ⟨689, true, (133031/1000000)⟩, ⟨568, true, (6141/50000)⟩, ⟨456, true, (142631/1000000)⟩, ⟨269, false, (22831/40000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [61, 22, 21, 94, 90, 69, 4], ⟨678, true, (6103/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [48, 41, 35, 94, 92, 68, 27], ⟨179, true, (61161/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [48, 67, 23, 36, 32, 8, 73], ⟨457, true, (131031/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [49, 68, 24, 37, 16, 8, 27], ⟨578, true, (165537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 84, 88, 92, 36, 100, 34], ⟨56, true, (175257/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 85, 89, 93, 88, 13, 2], ⟨567, true, (13827/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [51, 7, 83, 86, 50, 101, 98], ⟨16, true, (33729/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [61, 7, 82, 87, 56, 92, 16], ⟨126, true, (109669/500000)⟩⟩]
def state40 : List Endpoint := [⟨126, true, (109669/500000)⟩, ⟨16, true, (33729/250000)⟩, ⟨567, true, (13827/125000)⟩, ⟨56, true, (175257/500000)⟩, ⟨578, true, (165537/1000000)⟩, ⟨457, true, (131031/1000000)⟩, ⟨179, true, (61161/500000)⟩, ⟨678, true, (6103/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [61, 76, 45, 16, 87, 80, 35], ⟨478, true, (140737/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 8, 85, 86, 107, 45, 40], ⟨26, true, (30219/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [61, 76, 6, 78, 42, 107, 41], ⟨27, true, (36897/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [62, 77, 7, 79, 107, 55, 26], ⟨37, true, (220183/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [63, 78, 8, 80, 7, 5, 102], ⟨67, true, (16307/125000)⟩⟩, ⟨.polynomial 33, [2, 106, 96], ⟨25, true, (83397/250000)⟩⟩, ⟨.polynomial 34, [4, 104, 96], ⟨28, true, (67419/200000)⟩⟩, ⟨.polynomial 35, [3, 36, 89], ⟨39, true, (203441/500000)⟩⟩]
def state41 : List Endpoint := [⟨39, true, (203441/500000)⟩, ⟨28, true, (67419/200000)⟩, ⟨25, true, (83397/250000)⟩, ⟨67, true, (16307/125000)⟩, ⟨37, true, (220183/1000000)⟩, ⟨27, true, (36897/250000)⟩, ⟨26, true, (30219/200000)⟩, ⟨478, true, (140737/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 36, [110, 109, 13], ⟨45, true, (317031/1000000)⟩⟩, ⟨.polynomial 37, [110, 34, 13], ⟨58, true, (51909/125000)⟩⟩, ⟨.polynomial 38, [5, 39, 83], ⟨69, true, (63431/200000)⟩⟩, ⟨.polynomial 69, [38, 101, 24], ⟨258, true, (341763/1000000)⟩⟩, ⟨.polynomial 39, [12, 102, 63], ⟨128, true, (219141/500000)⟩⟩, ⟨.polynomial 70, [103, 39, 25], ⟨289, true, (112287/250000)⟩⟩, ⟨.polynomial 40, [102, 99, 23], ⟨347, true, (65479/200000)⟩⟩, ⟨.polynomial 41, [103, 98, 23], ⟨349, true, (49213/125000)⟩⟩]
def state42 : List Endpoint := [⟨349, true, (49213/125000)⟩, ⟨347, true, (65479/200000)⟩, ⟨289, true, (112287/250000)⟩, ⟨128, true, (219141/500000)⟩, ⟨258, true, (341763/1000000)⟩, ⟨69, true, (63431/200000)⟩, ⟨58, true, (51909/125000)⟩, ⟨45, true, (317031/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨349, true, (49213/125000)⟩, ⟨347, true, (65479/200000)⟩, ⟨289, true, (112287/250000)⟩, ⟨128, true, (219141/500000)⟩, ⟨258, true, (341763/1000000)⟩, ⟨69, true, (63431/200000)⟩, ⟨58, true, (51909/125000)⟩, ⟨45, true, (317031/1000000)⟩, ⟨39, true, (203441/500000)⟩, ⟨28, true, (67419/200000)⟩, ⟨25, true, (83397/250000)⟩, ⟨67, true, (16307/125000)⟩, ⟨37, true, (220183/1000000)⟩, ⟨27, true, (36897/250000)⟩, ⟨26, true, (30219/200000)⟩, ⟨478, true, (140737/1000000)⟩, ⟨567, true, (13827/125000)⟩, ⟨578, true, (165537/1000000)⟩, ⟨179, true, (61161/500000)⟩, ⟨678, true, (6103/62500)⟩, ⟨469, true, (25963/125000)⟩, ⟨146, true, (7147/20000)⟩, ⟨689, true, (133031/1000000)⟩, ⟨456, true, (142631/1000000)⟩, ⟨269, false, (22831/40000)⟩, ⟨89, true, (184757/500000)⟩, ⟨34, true, (380167/1000000)⟩, ⟨79, true, (93699/1000000)⟩, ⟨149, true, (1223/10000)⟩, ⟨137, true, (319/2500)⟩, ⟨167, true, (24683/250000)⟩, ⟨136, true, (118019/1000000)⟩, ⟨168, true, (15743/125000)⟩, ⟨13, true, (5081/31250)⟩, ⟨347, false, (25897/40000)⟩, ⟨69, false, (13401/20000)⟩, ⟨56, false, (10954/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124297/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 22, 23, 24, 26, 28, 30, 31, 36, 40, 45, 47, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 43, [29, 63, 18], ⟨139, true, (171461/500000)⟩⟩, ⟨.polynomial 44, [67, 66, 20], ⟨378, true, (4432/15625)⟩⟩, ⟨.polynomial 45, [67, 66, 24], ⟨389, true, (319031/1000000)⟩⟩, ⟨.polynomial 46, [62, 18, 58], ⟨148, true, (326737/1000000)⟩⟩, ⟨.polynomial 47, [61, 21, 59], ⟨158, true, (351537/1000000)⟩⟩, ⟨.polynomial 48, [35, 23, 59], ⟨169, true, (157027/500000)⟩⟩, ⟨.polynomial 51, [67, 34, 66, 2, 43], ⟨489, true, (17059/125000)⟩⟩, ⟨.polynomial 52, [14, 63, 46, 67, 44], ⟨59, true, (63951/500000)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (63951/500000)⟩, ⟨489, true, (17059/125000)⟩, ⟨169, true, (157027/500000)⟩, ⟨158, true, (351537/1000000)⟩, ⟨148, true, (326737/1000000)⟩, ⟨389, true, (319031/1000000)⟩, ⟨378, true, (4432/15625)⟩, ⟨139, true, (171461/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [69, 64, 68, 3, 45], ⟨589, true, (2111/15625)⟩⟩, ⟨.polynomial 54, [95, 5, 93, 12, 57], ⟨18, true, (2724/15625)⟩⟩, ⟨.polynomial 9, [80, 66, 9, 72, 52], ⟨149, true, (61151/500000)⟩⟩, ⟨.polynomial 71, [17, 82, 90, 15, 64], ⟨568, true, (30767/250000)⟩⟩, ⟨.polynomial 72, [91, 14, 37, 83, 65], ⟨689, true, (66543/500000)⟩⟩, ⟨.polynomial 55, [14, 5, 76, 20, 13, 95, 65], ⟨479, true, (123223/1000000)⟩⟩, ⟨.polynomial 56, [12, 6, 11, 96, 77, 20, 66], ⟨789, true, (119339/1000000)⟩⟩, ⟨.polynomial 58, [79, 24, 20, 91, 23, 86, 61], ⟨36, true, (113177/1000000)⟩⟩]
def state44 : List Endpoint := [⟨36, true, (113177/1000000)⟩, ⟨789, true, (119339/1000000)⟩, ⟨479, true, (123223/1000000)⟩, ⟨689, true, (66543/500000)⟩, ⟨568, true, (30767/250000)⟩, ⟨149, true, (61151/500000)⟩, ⟨18, true, (2724/15625)⟩, ⟨589, true, (2111/15625)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 60, [91, 47, 39, 54, 89, 83, 60], ⟨256, true, (2519/20000)⟩⟩, ⟨.polynomial 61, [103, 75, 7, 90, 26, 38, 64], ⟨46, true, (87137/500000)⟩⟩, ⟨.polynomial 17, [96, 12, 92, 82, 56, 38, 62], ⟨269, true, (27909/125000)⟩⟩, ⟨.polynomial 18, [45, 74, 103, 17, 52, 34, 63], ⟨78, true, (251/1600)⟩⟩, ⟨.polynomial 64, [4, 2, 89], ⟨34, true, (380451/1000000)⟩⟩, ⟨.polynomial 65, [5, 100, 86], ⟨38, true, (299177/1000000)⟩⟩, ⟨.polynomial 20, [105, 49, 8], ⟨49, true, (154961/500000)⟩⟩, ⟨.polynomial 21, [105, 3, 40], ⟨58, true, (103853/250000)⟩⟩]
def state45 : List Endpoint := [⟨58, true, (103853/250000)⟩, ⟨49, true, (154961/500000)⟩, ⟨38, true, (299177/1000000)⟩, ⟨34, true, (380451/1000000)⟩, ⟨78, true, (251/1600)⟩, ⟨269, true, (27909/125000)⟩, ⟨46, true, (87137/500000)⟩, ⟨256, true, (2519/20000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 22, [4, 51, 9], ⟨89, true, (369913/1000000)⟩⟩, ⟨.polynomial 66, [8, 96, 13], ⟨258, true, (171009/500000)⟩⟩, ⟨.polynomial 23, [97, 7, 13], ⟨289, true, (224679/500000)⟩⟩, ⟨.polynomial 67, [21, 51], ⟨129, true, (138829/1000000)⟩⟩, ⟨.polynomial 29, [29, 73], ⟨357, true, (11199/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [82, 100, 108, 43, 36, 104, 90], ⟨456, true, (28527/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [83, 101, 109, 44, 6, 4], ⟨568, true, (30783/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [84, 102, 110, 45, 6, 4], ⟨689, true, (26637/200000)⟩⟩]
def state46 : List Endpoint := [⟨689, true, (26637/200000)⟩, ⟨568, true, (30783/250000)⟩, ⟨456, true, (28527/200000)⟩, ⟨357, true, (11199/62500)⟩, ⟨129, true, (138829/1000000)⟩, ⟨289, true, (224679/500000)⟩, ⟨258, true, (171009/500000)⟩, ⟨89, true, (369913/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [84, 3, 114, 44, 83, 73], ⟨378, false, (477087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [84, 98, 112, 17, 117, 103, 29], ⟨146, true, (357387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [85, 99, 113, 18, 117, 35, 49], ⟨467, true, (141463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [86, 100, 114, 19, 12, 35, 28], ⟨469, true, (25979/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [86, 22, 63, 119, 115, 94, 4], ⟨678, true, (48833/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [73, 53, 48, 119, 117, 93, 31], ⟨179, true, (30581/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [73, 92, 65, 49, 45, 8, 98], ⟨457, true, (26207/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [74, 93, 66, 50, 15, 8, 30], ⟨578, true, (16603/100000)⟩⟩]
def state47 : List Endpoint := [⟨578, true, (16603/100000)⟩, ⟨457, true, (26207/200000)⟩, ⟨179, true, (30581/250000)⟩, ⟨678, true, (48833/500000)⟩, ⟨469, true, (25979/125000)⟩, ⟨467, true, (141463/1000000)⟩, ⟨146, true, (357387/1000000)⟩, ⟨378, false, (477087/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨578, true, (16603/100000)⟩, ⟨457, true, (26207/200000)⟩, ⟨179, true, (30581/250000)⟩, ⟨678, true, (48833/500000)⟩, ⟨469, true, (25979/125000)⟩, ⟨467, true, (141463/1000000)⟩, ⟨146, true, (357387/1000000)⟩, ⟨378, false, (477087/1000000)⟩, ⟨689, true, (26637/200000)⟩, ⟨568, true, (30783/250000)⟩, ⟨456, true, (28527/200000)⟩, ⟨357, true, (11199/62500)⟩, ⟨129, true, (138829/1000000)⟩, ⟨89, true, (369913/1000000)⟩, ⟨38, true, (299177/1000000)⟩, ⟨34, true, (380451/1000000)⟩, ⟨78, true, (251/1600)⟩, ⟨269, true, (27909/125000)⟩, ⟨256, true, (2519/20000)⟩, ⟨149, true, (61151/500000)⟩, ⟨148, true, (326737/1000000)⟩, ⟨45, true, (317031/1000000)⟩, ⟨28, true, (67419/200000)⟩, ⟨25, true, (83397/250000)⟩, ⟨27, true, (36897/250000)⟩, ⟨79, true, (93699/1000000)⟩, ⟨137, true, (319/2500)⟩, ⟨167, true, (24683/250000)⟩, ⟨136, true, (118019/1000000)⟩, ⟨168, true, (15743/125000)⟩, ⟨13, true, (5081/31250)⟩, ⟨347, false, (25897/40000)⟩, ⟨69, false, (13401/20000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (103811/1000000)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (821166127127/1000000000000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨124, false, (875703/1000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 19, 20, 21, 23, 29, 36, 47, 49, 50, 53, 67, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [45, 64, 68, 72, 23, 80, 21], ⟨56, true, (87641/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [32, 6, 62, 65, 31, 80, 77], ⟨16, true, (33731/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [41, 6, 61, 66, 36, 71, 14], ⟨126, true, (21941/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 56, 29, 14, 66, 60, 23], ⟨478, true, (140797/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [11, 7, 64, 65, 86, 28, 26], ⟨26, true, (151223/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [41, 56, 5, 58, 28, 86, 27], ⟨27, true, (73831/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [42, 57, 6, 59, 86, 36, 20], ⟨37, true, (22019/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [43, 58, 7, 60, 6, 5, 81], ⟨67, true, (130489/1000000)⟩⟩]
def state48 : List Endpoint := [⟨67, true, (130489/1000000)⟩, ⟨37, true, (22019/100000)⟩, ⟨27, true, (73831/500000)⟩, ⟨26, true, (151223/1000000)⟩, ⟨478, true, (140797/1000000)⟩, ⟨126, true, (21941/100000)⟩, ⟨16, true, (33731/250000)⟩, ⟨56, true, (87641/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 33, [2, 85, 75], ⟨25, true, (166831/500000)⟩⟩, ⟨.polynomial 34, [4, 83, 75], ⟨28, true, (337223/1000000)⟩⟩, ⟨.polynomial 35, [3, 35, 68], ⟨39, true, (406889/1000000)⟩⟩, ⟨.polynomial 36, [89, 88, 12], ⟨45, true, (63407/200000)⟩⟩, ⟨.polynomial 37, [89, 28, 12], ⟨58, true, (83181/200000)⟩⟩, ⟨.polynomial 38, [5, 38, 63], ⟨69, true, (79297/250000)⟩⟩, ⟨.polynomial 69, [32, 80, 23], ⟨258, true, (171041/500000)⟩⟩, ⟨.polynomial 39, [12, 81, 44], ⟨128, true, (219177/500000)⟩⟩]
def state49 : List Endpoint := [⟨128, true, (219177/500000)⟩, ⟨258, true, (171041/500000)⟩, ⟨69, true, (79297/250000)⟩, ⟨58, true, (83181/200000)⟩, ⟨45, true, (63407/200000)⟩, ⟨39, true, (406889/1000000)⟩, ⟨28, true, (337223/1000000)⟩, ⟨25, true, (166831/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 70, [82, 33, 24], ⟨289, true, (449457/1000000)⟩⟩, ⟨.polynomial 40, [81, 78, 22], ⟨347, true, (327463/1000000)⟩⟩, ⟨.polynomial 41, [82, 77, 22], ⟨349, true, (49229/125000)⟩⟩, ⟨.polynomial 44, [80, 79, 22], ⟨378, true, (141833/500000)⟩⟩, ⟨.polynomial 45, [80, 79, 28], ⟨389, true, (63837/200000)⟩⟩, ⟨.polynomial 46, [76, 17, 72], ⟨148, true, (326797/1000000)⟩⟩, ⟨.polynomial 47, [75, 22, 73], ⟨158, true, (35203/100000)⟩⟩, ⟨.polynomial 48, [50, 25, 73], ⟨169, true, (39257/125000)⟩⟩]
def state50 : List Endpoint := [⟨169, true, (39257/125000)⟩, ⟨158, true, (35203/100000)⟩, ⟨148, true, (326797/1000000)⟩, ⟨389, true, (63837/200000)⟩, ⟨378, true, (141833/500000)⟩, ⟨349, true, (49229/125000)⟩, ⟨347, true, (327463/1000000)⟩, ⟨289, true, (449457/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [81, 43, 80, 2, 57], ⟨489, true, (13649/100000)⟩⟩, ⟨.polynomial 52, [13, 77, 60, 81, 58], ⟨59, true, (3997/31250)⟩⟩, ⟨.polynomial 53, [83, 78, 82, 3, 59], ⟨589, true, (67627/500000)⟩⟩, ⟨.polynomial 54, [108, 5, 106, 11, 71], ⟨18, true, (87183/500000)⟩⟩, ⟨.polynomial 71, [15, 94, 102, 13, 77], ⟨568, true, (61611/500000)⟩⟩, ⟨.polynomial 72, [103, 12, 42, 95, 78], ⟨689, true, (133201/1000000)⟩⟩, ⟨.polynomial 55, [12, 4, 88, 18, 11, 107, 78], ⟨479, true, (7703/62500)⟩⟩, ⟨.polynomial 56, [11, 5, 10, 108, 89, 18, 79], ⟨789, true, (59713/500000)⟩⟩]
def state51 : List Endpoint := [⟨789, true, (59713/500000)⟩, ⟨479, true, (7703/62500)⟩, ⟨689, true, (133201/1000000)⟩, ⟨568, true, (61611/500000)⟩, ⟨18, true, (87183/500000)⟩, ⟨589, true, (67627/500000)⟩, ⟨59, true, (3997/31250)⟩, ⟨489, true, (13649/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨789, true, (59713/500000)⟩, ⟨479, true, (7703/62500)⟩, ⟨689, true, (133201/1000000)⟩, ⟨568, true, (61611/500000)⟩, ⟨18, true, (87183/500000)⟩, ⟨589, true, (67627/500000)⟩, ⟨59, true, (3997/31250)⟩, ⟨489, true, (13649/100000)⟩, ⟨169, true, (39257/125000)⟩, ⟨148, true, (326797/1000000)⟩, ⟨378, true, (141833/500000)⟩, ⟨349, true, (49229/125000)⟩, ⟨347, true, (327463/1000000)⟩, ⟨69, true, (79297/250000)⟩, ⟨45, true, (63407/200000)⟩, ⟨39, true, (406889/1000000)⟩, ⟨28, true, (337223/1000000)⟩, ⟨25, true, (166831/500000)⟩, ⟨67, true, (130489/1000000)⟩, ⟨37, true, (22019/100000)⟩, ⟨27, true, (73831/500000)⟩, ⟨26, true, (151223/1000000)⟩, ⟨478, true, (140797/1000000)⟩, ⟨578, true, (16603/100000)⟩, ⟨469, true, (25979/125000)⟩, ⟨146, true, (357387/1000000)⟩, ⟨456, true, (28527/200000)⟩, ⟨34, true, (380451/1000000)⟩, ⟨79, true, (93699/1000000)⟩, ⟨137, true, (319/2500)⟩, ⟨136, true, (118019/1000000)⟩, ⟨13, true, (5081/31250)⟩, ⟨347, false, (25897/40000)⟩, ⟨69, false, (13401/20000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨358, false, (115822703033/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨128, false, (166775189669/200000000000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 36, 38, 42, 47, 57, 58, 60, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 58, [57, 16, 13, 69, 15, 64, 41], ⟨36, true, (56597/500000)⟩⟩, ⟨.polynomial 60, [69, 31, 27, 36, 67, 61, 40], ⟨256, true, (125951/1000000)⟩⟩, ⟨.polynomial 61, [81, 54, 6, 68, 18, 27, 44], ⟨46, true, (174347/1000000)⟩⟩, ⟨.polynomial 17, [74, 11, 70, 60, 38, 27, 42], ⟨269, true, (111657/500000)⟩⟩, ⟨.polynomial 18, [31, 53, 81, 14, 35, 26, 43], ⟨78, true, (78461/500000)⟩⟩, ⟨.polynomial 64, [4, 2, 67], ⟨34, true, (380541/1000000)⟩⟩, ⟨.polynomial 65, [5, 78, 64], ⟨38, true, (149597/500000)⟩⟩, ⟨.polynomial 20, [83, 35, 8], ⟨49, true, (309947/1000000)⟩⟩]
def state52 : List Endpoint := [⟨49, true, (309947/1000000)⟩, ⟨38, true, (149597/500000)⟩, ⟨34, true, (380541/1000000)⟩, ⟨78, true, (78461/500000)⟩, ⟨269, true, (111657/500000)⟩, ⟨46, true, (174347/1000000)⟩, ⟨256, true, (125951/1000000)⟩, ⟨36, true, (56597/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 21, [83, 3, 31], ⟨58, true, (25997/62500)⟩⟩, ⟨.polynomial 22, [4, 37, 9], ⟨89, true, (370047/1000000)⟩⟩, ⟨.polynomial 66, [8, 74, 13], ⟨258, true, (342173/1000000)⟩⟩, ⟨.polynomial 23, [75, 7, 13], ⟨289, true, (89903/200000)⟩⟩, ⟨.polynomial 29, [24, 52], ⟨357, true, (179221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [60, 77, 85, 34, 27, 81, 68], ⟨456, true, (35659/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [61, 78, 86, 35, 5, 3], ⟨568, true, (24649/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [62, 79, 87, 36, 5, 3], ⟨689, true, (133233/1000000)⟩⟩]
def state53 : List Endpoint := [⟨689, true, (133233/1000000)⟩, ⟨568, true, (24649/200000)⟩, ⟨456, true, (35659/250000)⟩, ⟨357, true, (179221/1000000)⟩, ⟨289, true, (89903/200000)⟩, ⟨258, true, (342173/1000000)⟩, ⟨89, true, (370047/1000000)⟩, ⟨58, true, (25997/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [62, 3, 91, 35, 61, 53], ⟨378, false, (238543/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 75, 89, 16, 93, 29, 39], ⟨467, true, (141487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [63, 76, 90, 17, 10, 29, 25], ⟨469, true, (207869/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [63, 20, 47, 95, 91, 71, 3], ⟨678, true, (97671/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [53, 68, 48, 38, 34, 6, 74], ⟨457, true, (32759/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [54, 69, 49, 39, 12, 6, 26], ⟨578, true, (16621/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 84, 88, 92, 39, 100, 36], ⟨56, true, (350577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [55, 5, 82, 85, 54, 100, 97], ⟨16, true, (67463/500000)⟩⟩]
def state54 : List Endpoint := [⟨16, true, (67463/500000)⟩, ⟨56, true, (350577/1000000)⟩, ⟨578, true, (16621/100000)⟩, ⟨457, true, (32759/250000)⟩, ⟨678, true, (97671/1000000)⟩, ⟨469, true, (207869/1000000)⟩, ⟨467, true, (141487/1000000)⟩, ⟨378, false, (238543/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 75, 53, 11, 85, 79, 33], ⟨478, true, (140819/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [8, 5, 83, 84, 105, 45, 41], ⟨26, true, (75631/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [62, 75, 4, 77, 43, 105, 42], ⟨27, true, (29537/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [63, 76, 5, 78, 105, 58, 20], ⟨37, true, (6881/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [64, 77, 6, 79, 5, 4, 100], ⟨67, true, (261/2000)⟩⟩, ⟨.polynomial 33, [2, 104, 94], ⟨25, true, (66737/200000)⟩⟩, ⟨.polynomial 34, [4, 102, 94], ⟨28, true, (168631/500000)⟩⟩, ⟨.polynomial 35, [3, 59, 87], ⟨39, true, (406891/1000000)⟩⟩]
def state55 : List Endpoint := [⟨39, true, (406891/1000000)⟩, ⟨28, true, (168631/500000)⟩, ⟨25, true, (66737/200000)⟩, ⟨67, true, (261/2000)⟩, ⟨37, true, (6881/31250)⟩, ⟨27, true, (29537/200000)⟩, ⟨26, true, (75631/500000)⟩, ⟨478, true, (140819/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨39, true, (406891/1000000)⟩, ⟨28, true, (168631/500000)⟩, ⟨25, true, (66737/200000)⟩, ⟨67, true, (261/2000)⟩, ⟨27, true, (29537/200000)⟩, ⟨26, true, (75631/500000)⟩, ⟨478, true, (140819/1000000)⟩, ⟨578, true, (16621/100000)⟩, ⟨457, true, (32759/250000)⟩, ⟨678, true, (97671/1000000)⟩, ⟨469, true, (207869/1000000)⟩, ⟨467, true, (141487/1000000)⟩, ⟨378, false, (238543/500000)⟩, ⟨689, true, (133233/1000000)⟩, ⟨568, true, (24649/200000)⟩, ⟨456, true, (35659/250000)⟩, ⟨89, true, (370047/1000000)⟩, ⟨34, true, (380541/1000000)⟩, ⟨78, true, (78461/500000)⟩, ⟨269, true, (111657/500000)⟩, ⟨256, true, (125951/1000000)⟩, ⟨59, true, (3997/31250)⟩, ⟨169, true, (39257/125000)⟩, ⟨79, true, (93699/1000000)⟩, ⟨137, true, (319/2500)⟩, ⟨136, true, (118019/1000000)⟩, ⟨13, true, (5081/31250)⟩, ⟨347, false, (25897/40000)⟩, ⟨69, false, (13401/20000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (875703/1000000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (67111558939/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268549/500000)⟩, ⟨245, true, (174294832301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 26, 27, 28, 30, 38, 40, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 36, [68, 67, 8], ⟨45, true, (79259/250000)⟩⟩, ⟨.polynomial 37, [68, 19, 8], ⟨58, true, (104033/250000)⟩⟩, ⟨.polynomial 38, [5, 25, 43], ⟨69, true, (317199/1000000)⟩⟩, ⟨.polynomial 69, [23, 60, 17], ⟨258, true, (85549/250000)⟩⟩, ⟨.polynomial 70, [61, 23, 17], ⟨289, true, (449547/1000000)⟩⟩, ⟨.polynomial 40, [60, 57, 16], ⟨347, true, (327487/1000000)⟩⟩, ⟨.polynomial 41, [61, 56, 16], ⟨349, true, (393869/1000000)⟩⟩, ⟨.polynomial 44, [59, 58, 16], ⟨378, true, (283671/1000000)⟩⟩]
def state56 : List Endpoint := [⟨378, true, (283671/1000000)⟩, ⟨349, true, (393869/1000000)⟩, ⟨347, true, (327487/1000000)⟩, ⟨289, true, (449547/1000000)⟩, ⟨258, true, (85549/250000)⟩, ⟨69, true, (317199/1000000)⟩, ⟨58, true, (104033/250000)⟩, ⟨45, true, (79259/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 45, [59, 58, 21], ⟨389, true, (319233/1000000)⟩⟩, ⟨.polynomial 46, [55, 15, 51], ⟨148, true, (326819/1000000)⟩⟩, ⟨.polynomial 47, [54, 17, 52], ⟨158, true, (35221/100000)⟩⟩, ⟨.polynomial 53, [59, 54, 58, 0, 40], ⟨589, true, (33827/250000)⟩⟩, ⟨.polynomial 71, [10, 69, 76, 8, 52], ⟨568, true, (61639/500000)⟩⟩, ⟨.polynomial 72, [77, 8, 29, 70, 53], ⟨689, true, (66619/500000)⟩⟩, ⟨.polynomial 55, [8, 35, 63, 13, 7, 81, 53], ⟨479, true, (24651/200000)⟩⟩, ⟨.polynomial 56, [7, 36, 6, 82, 64, 13, 54], ⟨789, true, (23891/200000)⟩⟩]
def state57 : List Endpoint := [⟨789, true, (23891/200000)⟩, ⟨479, true, (24651/200000)⟩, ⟨689, true, (66619/500000)⟩, ⟨568, true, (61639/500000)⟩, ⟨589, true, (33827/250000)⟩, ⟨158, true, (35221/100000)⟩, ⟨148, true, (326819/1000000)⟩, ⟨389, true, (319233/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 58, [66, 17, 13, 77, 16, 73, 51], ⟨36, true, (283/2500)⟩⟩, ⟨.polynomial 60, [77, 42, 32, 47, 75, 70, 50], ⟨256, true, (1968/15625)⟩⟩, ⟨.polynomial 17, [81, 40, 77, 68, 48, 28, 51], ⟨269, true, (8933/40000)⟩⟩, ⟨.polynomial 18, [36, 61, 88, 11, 45, 25, 52], ⟨78, true, (156937/1000000)⟩⟩, ⟨.polynomial 21, [87, 0, 27], ⟨58, true, (416147/1000000)⟩⟩, ⟨.polynomial 22, [1, 44, 5], ⟨89, true, (370091/1000000)⟩⟩, ⟨.polynomial 66, [4, 79, 9], ⟨258, true, (34223/100000)⟩⟩, ⟨.polynomial 23, [80, 4, 9], ⟨289, true, (449563/1000000)⟩⟩]
def state58 : List Endpoint := [⟨289, true, (449563/1000000)⟩, ⟨258, true, (34223/100000)⟩, ⟨89, true, (370091/1000000)⟩, ⟨58, true, (416147/1000000)⟩, ⟨78, true, (156937/1000000)⟩, ⟨269, true, (8933/40000)⟩, ⟨256, true, (1968/15625)⟩, ⟨36, true, (283/2500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨289, true, (449563/1000000)⟩, ⟨258, true, (34223/100000)⟩, ⟨89, true, (370091/1000000)⟩, ⟨58, true, (416147/1000000)⟩, ⟨36, true, (283/2500)⟩, ⟨479, true, (24651/200000)⟩, ⟨589, true, (33827/250000)⟩, ⟨148, true, (326819/1000000)⟩, ⟨347, true, (327487/1000000)⟩, ⟨45, true, (79259/250000)⟩, ⟨39, true, (406891/1000000)⟩, ⟨28, true, (168631/500000)⟩, ⟨25, true, (66737/200000)⟩, ⟨67, true, (261/2000)⟩, ⟨27, true, (29537/200000)⟩, ⟨26, true, (75631/500000)⟩, ⟨478, true, (140819/1000000)⟩, ⟨378, false, (238543/500000)⟩, ⟨79, true, (93699/1000000)⟩, ⟨137, true, (319/2500)⟩, ⟨13, true, (5081/31250)⟩, ⟨347, false, (25897/40000)⟩, ⟨69, false, (13401/20000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (206153274259/250000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨234, false, (655193103273/1000000000000)⟩, ⟨49, false, (80093628267/100000000000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨28, false, (114414989483/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (8386255379/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 7, 9, 12, 14, 18, 23, 24, 25, 26, 27, 28, 29, 30, 36, 47, 48, 50, 51, 52, 53, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 78, 79, 80, 81, 82, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 29, [8, 26], ⟨357, true, (35847/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [32, 46, 50, 16, 4, 2], ⟨568, true, (61643/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [33, 47, 51, 17, 4, 2], ⟨689, true, (133247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [33, 43, 52, 7, 55, 11, 19], ⟨467, true, (17687/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [33, 9, 22, 56, 53, 40, 1], ⟨678, true, (97673/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [27, 37, 23, 18, 8, 3, 11], ⟨578, true, (6651/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [34, 49, 52, 54, 18, 60, 15], ⟨56, true, (350581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [28, 3, 48, 50, 27, 60, 58], ⟨16, true, (134927/1000000)⟩⟩]
def state59 : List Endpoint := [⟨16, true, (134927/1000000)⟩, ⟨56, true, (350581/1000000)⟩, ⟨578, true, (6651/40000)⟩, ⟨678, true, (97673/1000000)⟩, ⟨467, true, (17687/125000)⟩, ⟨689, true, (133247/1000000)⟩, ⟨568, true, (61643/500000)⟩, ⟨357, true, (35847/200000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [33, 43, 27, 7, 50, 46, 15], ⟨478, true, (140827/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [26, 4, 49, 50, 65, 23, 20], ⟨26, true, (75637/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [34, 43, 4, 45, 22, 65, 21], ⟨27, true, (36923/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [35, 44, 5, 46, 4, 3, 60], ⟨67, true, (16313/125000)⟩⟩, ⟨.polynomial 34, [2, 61, 57], ⟨28, true, (168637/500000)⟩⟩, ⟨.polynomial 38, [1, 31, 45], ⟨69, true, (317203/1000000)⟩⟩, ⟨.polynomial 40, [57, 55, 10], ⟨347, true, (40937/125000)⟩⟩, ⟨.polynomial 46, [52, 6, 48], ⟨148, true, (326827/1000000)⟩⟩]
def state60 : List Endpoint := [⟨148, true, (326827/1000000)⟩, ⟨347, true, (40937/125000)⟩, ⟨69, true, (317203/1000000)⟩, ⟨28, true, (168637/500000)⟩, ⟨67, true, (16313/125000)⟩, ⟨27, true, (36923/250000)⟩, ⟨26, true, (75637/500000)⟩, ⟨478, true, (140827/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨148, true, (326827/1000000)⟩, ⟨347, true, (40937/125000)⟩, ⟨69, true, (317203/1000000)⟩, ⟨28, true, (168637/500000)⟩, ⟨27, true, (36923/250000)⟩, ⟨478, true, (140827/1000000)⟩, ⟨678, true, (97673/1000000)⟩, ⟨39, true, (406891/1000000)⟩, ⟨378, false, (238543/500000)⟩, ⟨137, true, (319/2500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (219059/250000)⟩, ⟨345, false, (57888441061/125000000000)⟩, ⟨289, false, (174391/200000)⟩, ⟨38, false, (280641178949/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 5, 7, 11, 26, 33, 35, 39, 41, 42, 43, 46, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 71, 72] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 58, [20, 3, 2, 27, 7, 26, 13], ⟨36, true, (56601/500000)⟩⟩, ⟨.polynomial 29, [2, 13], ⟨357, true, (4481/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [16, 23, 31, 1, 34, 3, 7], ⟨467, true, (283/2000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [14, 20, 12, 1, 26, 22, 3], ⟨478, true, (14083/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 10, 25, 26, 38, 8, 7], ⟨26, true, (75639/500000)⟩⟩, ⟨.polynomial 34, [0, 34, 31], ⟨28, true, (168639/500000)⟩⟩, ⟨.polynomial 40, [30, 28, 3], ⟨347, true, (131/400)⟩⟩, ⟨.polynomial 46, [25, 3, 22], ⟨148, true, (32683/100000)⟩⟩]
def state61 : List Endpoint := [⟨148, true, (32683/100000)⟩, ⟨347, true, (131/400)⟩, ⟨28, true, (168639/500000)⟩, ⟨26, true, (75639/500000)⟩, ⟨478, true, (14083/100000)⟩, ⟨467, true, (283/2000)⟩, ⟨357, true, (4481/25000)⟩, ⟨36, true, (56601/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-168639/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-32683/100000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-131/400),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation16
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation16
def factor16 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
def factor19 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (168639/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((168639/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (32683/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((32683/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (131/400)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((131/400):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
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
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := p.contact_order
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation16.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation16.rel.index facts true).getD [] = (CoordinateRelation16.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.rel.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((14987/100000),(575457/1000000)), ((2002/15625),(469703/1000000)), ((107519/200000),(219059/250000)), ((13443/25000),(218923/250000)), ((13443/25000),(219059/250000)), ((13443/25000),(218923/250000)), ((420457/1000000),(839001/1000000)), ((124313/1000000),(487843/1000000)), ((2002/15625),(306437/500000)), ((98109/250000),(782699/1000000)), ((715457/1000000),1), ((31077/250000),(274431/500000)), ((2002/15625),(31657/55000)), ((715457/1000000),1)]

def box0 : Box := [((149709/1000000),(575457/1000000)), ((1281/10000),(469703/1000000)), ((268327/500000),(219059/250000)), ((537397/1000000),(875703/1000000)), ((268549/500000),(219059/250000)), ((268549/500000),(218923/250000)), ((419749/1000000),(839149/1000000)), ((124299/1000000),(488713/1000000)), ((128049/1000000),(613083/1000000)), ((39157/100000),(391359/500000)), ((714749/1000000),1), ((31077/250000),(548873/1000000)), ((1281/10000),(31657/55000)), ((714749/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(149709/1000000)⟩, ⟨1,1,true,(1281/10000)⟩, ⟨2,12,true,(1281/10000)⟩, ⟨3,11,true,(31077/250000)⟩, ⟨4,3,true,(537117/1000000)⟩, ⟨5,11,false,(548873/1000000)⟩, ⟨6,3,true,(537397/1000000)⟩, ⟨7,5,false,(218923/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((149709/1000000),(575457/1000000)), ((1281/10000),(469703/1000000)), ((268549/500000),(219059/250000)), ((537397/1000000),(218923/250000)), ((268549/500000),(219059/250000)), ((537397/1000000),(218923/250000)), ((419749/1000000),(419553/500000)), ((124299/1000000),(488207/1000000)), ((64051/500000),(306437/500000)), ((39157/100000),(782699/1000000)), ((714749/1000000),1), ((31077/250000),(548873/1000000)), ((1281/10000),(31657/55000)), ((714749/1000000),1)]
def cutGroup1 : List Cut := [⟨8,6,false,(419553/500000)⟩, ⟨9,8,true,(64051/500000)⟩, ⟨10,8,false,(306437/500000)⟩, ⟨11,9,false,(782699/1000000)⟩, ⟨12,7,false,(488207/1000000)⟩, ⟨13,3,false,(218923/250000)⟩, ⟨13,5,true,(537397/1000000)⟩, ⟨14,2,true,(268549/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((7493/50000),(575457/1000000)), ((2002/15625),(469703/1000000)), ((268549/500000),(219059/250000)), ((537397/1000000),(218923/250000)), ((537397/1000000),(219059/250000)), ((537397/1000000),(218923/250000)), ((420083/1000000),(419553/500000)), ((124299/1000000),(488207/1000000)), ((64051/500000),(306437/500000)), ((392063/1000000),(782699/1000000)), ((715083/1000000),1), ((31077/250000),(548873/1000000)), ((2002/15625),(31657/55000)), ((715083/1000000),1)]
def cutGroup2 : List Cut := [⟨15,4,true,(537397/1000000)⟩, ⟨16,6,true,(420083/1000000)⟩, ⟨17,9,true,(392063/1000000)⟩, ⟨18,10,true,(715083/1000000)⟩, ⟨18,13,true,(715083/1000000)⟩, ⟨0,0,true,(7493/50000)⟩, ⟨1,1,true,(2002/15625)⟩, ⟨2,12,true,(2002/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((7493/50000),(575457/1000000)), ((2002/15625),(469703/1000000)), ((268549/500000),(219059/250000)), ((107519/200000),(218923/250000)), ((537397/1000000),(219059/250000)), ((107519/200000),(218923/250000)), ((420083/1000000),(419517/500000)), ((124313/1000000),(48797/100000)), ((2002/15625),(306437/500000)), ((392063/1000000),(782699/1000000)), ((715083/1000000),1), ((31077/250000),(274431/500000)), ((2002/15625),(31657/55000)), ((715083/1000000),1)]
def cutGroup3 : List Cut := [⟨4,3,true,(537407/1000000)⟩, ⟨5,11,false,(274431/500000)⟩, ⟨6,3,true,(107519/200000)⟩, ⟨19,7,true,(124313/1000000)⟩, ⟨8,6,false,(419517/500000)⟩, ⟨9,8,true,(2002/15625)⟩, ⟨12,7,false,(48797/100000)⟩, ⟨13,5,true,(107519/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((14987/100000),(575457/1000000)), ((2002/15625),(469703/1000000)), ((537397/1000000),(219059/250000)), ((13443/25000),(218923/250000)), ((107519/200000),(219059/250000)), ((107519/200000),(218923/250000)), ((105077/250000),(419517/500000)), ((124313/1000000),(48797/100000)), ((2002/15625),(306437/500000)), ((392287/1000000),(782699/1000000)), ((178827/250000),1), ((31077/250000),(274431/500000)), ((2002/15625),(31657/55000)), ((178827/250000),1)]
def cutGroup4 : List Cut := [⟨14,2,true,(537397/1000000)⟩, ⟨15,4,true,(107519/200000)⟩, ⟨16,6,true,(105077/250000)⟩, ⟨17,9,true,(392287/1000000)⟩, ⟨18,10,true,(178827/250000)⟩, ⟨18,13,true,(178827/250000)⟩, ⟨0,0,true,(14987/100000)⟩, ⟨6,3,true,(13443/25000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((14987/100000),(575457/1000000)), ((2002/15625),(469703/1000000)), ((107519/200000),(219059/250000)), ((13443/25000),(218923/250000)), ((13443/25000),(219059/250000)), ((13443/25000),(218923/250000)), ((420457/1000000),(839001/1000000)), ((124313/1000000),(487843/1000000)), ((2002/15625),(306437/500000)), ((98109/250000),(782699/1000000)), ((715457/1000000),1), ((31077/250000),(274431/500000)), ((2002/15625),(31657/55000)), ((178827/250000),1)]
def cutGroup5 : List Cut := [⟨8,6,false,(839001/1000000)⟩, ⟨12,7,false,(487843/1000000)⟩, ⟨13,5,true,(13443/25000)⟩, ⟨14,2,true,(107519/200000)⟩, ⟨15,4,true,(13443/25000)⟩, ⟨16,6,true,(420457/1000000)⟩, ⟨17,9,true,(98109/250000)⟩, ⟨18,10,true,(715457/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨18,13,true,(715457/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  exact coordinate_bounds p hbox hs hstate61


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmppmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmppmpm
