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

/-! The scalar contradiction of the CR/SH route Rppmmmppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmppmpp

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) true] ++ base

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
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨149, false, (464017/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (464017/1000000)⟩, ⟨378, false, (74105435339067/125500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨34, true, (86487107579219/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,9) false (464017/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((464017/1000000))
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
    cap_seed hs (4,5,1) true (464017/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((464017/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (74105435339067/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((74105435339067/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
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
    cap_seed hs (2,1,9) false (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((141208199/251000000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (103975137/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((103975137/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10990483723/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10990483723/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,8) 6
def clause : Clause := [[(1,[238]), (-1,[236]), (-1,[368]), (-1,[268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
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
def rel : Relation := Relation.plucker ⟨8,2,3,1,7⟩
def clause : Clause := [[(-1,[238, 178]), (-1,[128, 378]), (1,[278, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,6,7⟩
def clause : Clause := [[(1,[238, 678]), (-1,[268, 378]), (-1,[278, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,3,6,9⟩
def clause : Clause := [[(1,[238, 689]), (-1,[268, 389]), (-1,[289, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [[(1,[246, 38]), (-1,[468, 23]), (-1,[268, 34]), (-1,[248, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (-1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(-1,[134, 268]), (-1,[148, 236]), (1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 8 3 4 6 7
def clause : Clause := [[(-1,[346, 278]), (1,[467, 238]), (-1,[367, 248]), (-1,[347, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 8 3 4 6 9
def clause : Clause := [[(-1,[346, 289]), (1,[469, 238]), (-1,[369, 248]), (-1,[349, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 5 1 7 8
def clause : Clause := [[(-1,[157, 389]), (-1,[178, 359]), (1,[578, 139]), (-1,[158, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(1,[234, 168]), (-1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (3,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,2,6,7,8⟩
def clause : Clause := [[(1,[236, 378]), (-1,[237, 368]), (-1,[238, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(1,[136, 689]), (-1,[368, 169]), (-1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (-1,[235, 47]), (1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [[(-1,[236]), (-1,[268]), (1,[238]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (3,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [[(-1,[23, 245]), (1,[24, 235]), (-1,[25, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,2,1,8,9⟩
def clause : Clause := [[(-1,[123, 389]), (-1,[238, 139]), (1,[239, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 5 2 3 4 9
def clause : Clause := [[(-1,[234, 59]), (-1,[349, 25]), (1,[249, 35]), (-1,[239, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.supportPent (2,1,7,6,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.supportPent (6,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 3 4 0 5 6 8
def clause : Clause := [[(-1,[56, 348]), (1,[568, 34]), (-1,[68, 345]), (-1,[58, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(-1,[123]), (1,[126]), (1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [[(1,[134, 468]), (-1,[346, 148]), (-1,[348, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 1 7 0 3 4 8
def clause : Clause := [[(-1,[34, 178]), (-1,[348, 17]), (1,[48, 137]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(1,[156]), (1,[568]), (-1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨8,0,3,5,6⟩
def clause : Clause := [[(1,[38, 568]), (-1,[58, 368]), (-1,[68, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 1 7 2 3 4 8
def clause : Clause := [[(-1,[234, 178]), (-1,[348, 127]), (1,[248, 137]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,3,4,1)
def clause : Clause := [[(1,[234]), (1,[124]), (-1,[123]), (-1,[134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.1
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,1,7,6,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    signed_clause hs C119.terms (by
      have h := p.upper_area.2
      norm_num [C119.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 58, 48], ⟨236, false, (57061/250000)⟩⟩, ⟨.polynomial 1, [83, 62, 80, 66, 27], ⟨123, true, (21969/200000)⟩⟩, ⟨.polynomial 2, [0, 62, 65, 63, 20], ⟨128, true, (30257/125000)⟩⟩, ⟨.polynomial 3, [79, 56, 77, 60, 28], ⟨358, true, (50219/500000)⟩⟩, ⟨.polynomial 4, [2, 57, 67, 60, 11], ⟨234, true, (147711/500000)⟩⟩, ⟨.polynomial 4, [3, 58, 68, 61, 23], ⟨138, true, (61771/200000)⟩⟩, ⟨.polynomial 5, [62, 53, 61, 56, 16], ⟨136, true, (109609/1000000)⟩⟩, ⟨.polynomial 6, [84, 46, 79, 60, 18], ⟨48, true, (34821/250000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (34821/250000)⟩, ⟨136, true, (109609/1000000)⟩, ⟨138, true, (61771/200000)⟩, ⟨234, true, (147711/500000)⟩, ⟨358, true, (50219/500000)⟩, ⟨128, true, (30257/125000)⟩, ⟨123, true, (21969/200000)⟩, ⟨236, false, (57061/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [3, 47, 69, 61, 19], ⟨248, true, (150907/1000000)⟩⟩, ⟨.polynomial 8, [66, 43, 60, 50, 13], ⟨359, true, (132173/1000000)⟩⟩, ⟨.polynomial 9, [89, 66, 82, 8, 25], ⟨13, true, (108601/1000000)⟩⟩, ⟨.polynomial 10, [72, 40, 8, 51, 14], ⟨127, true, (96093/1000000)⟩⟩, ⟨.polynomial 11, [68, 46, 62, 55, 21], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [69, 42, 7, 53, 16], ⟨137, true, (6193/50000)⟩⟩, ⟨.polynomial 13, [77, 43, 11, 60, 21], ⟨278, true, (135479/1000000)⟩⟩, ⟨.polynomial 14, [78, 43, 12, 59, 22], ⟨289, true, (210687/1000000)⟩⟩]
def state1 : List Endpoint := [⟨289, true, (210687/1000000)⟩, ⟨278, true, (135479/1000000)⟩, ⟨137, true, (6193/50000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (96093/1000000)⟩, ⟨13, true, (108601/1000000)⟩, ⟨359, true, (132173/1000000)⟩, ⟨248, true, (150907/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [74, 62, 1, 64, 32], ⟨678, true, (23263/250000)⟩⟩, ⟨.polynomial 16, [75, 61, 1, 65, 33], ⟨689, true, (109937/1000000)⟩⟩, ⟨.polynomial 17, [56, 100, 76, 95, 9, 93, 41], ⟨246, true, (97391/1000000)⟩⟩, ⟨.polynomial 18, [75, 97, 91, 83, 8, 0, 44], ⟨126, true, (30103/250000)⟩⟩, ⟨.polynomial 19, [76, 78, 59, 84, 73, 0, 27], ⟨246, true, (36843/250000)⟩⟩, ⟨.polynomial 20, [76, 6, 70, 12, 75, 79, 37], ⟨467, true, (31733/250000)⟩⟩, ⟨.polynomial 21, [77, 6, 69, 13, 74, 80, 38], ⟨469, true, (17977/125000)⟩⟩, ⟨.polynomial 22, [63, 67, 52, 75, 62, 68, 29], ⟨478, true, (112813/1000000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (112813/1000000)⟩, ⟨469, true, (17977/125000)⟩, ⟨467, true, (31733/250000)⟩, ⟨246, true, (36843/250000)⟩, ⟨126, true, (30103/250000)⟩, ⟨246, true, (97391/1000000)⟩, ⟨689, true, (109937/1000000)⟩, ⟨678, true, (23263/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [60, 68, 53, 14, 59, 69, 30], ⟨578, true, (93023/1000000)⟩⟩, ⟨.polynomial 24, [71, 12, 69, 65, 70, 64, 36], ⟨789, true, (95159/1000000)⟩⟩, ⟨.polynomial 25, [108, 58, 102, 84, 106, 74, 43], ⟨68, true, (56069/500000)⟩⟩, ⟨.polynomial 26, [84, 0, 100, 75, 103, 65, 52], ⟨568, true, (106799/1000000)⟩⟩, ⟨.polynomial 27, [84, 86, 89, 76, 26, 66, 46], ⟨168, true, (47199/250000)⟩⟩, ⟨.polynomial 28, [106, 58, 101, 75, 18, 5, 40], ⟨78, true, (139347/1000000)⟩⟩, ⟨.polynomial 29, [25, 59, 91, 76, 28, 6, 41], ⟨278, true, (108047/500000)⟩⟩, ⟨.polynomial 30, [26, 59, 92, 75, 29, 68, 42], ⟨289, true, (138151/500000)⟩⟩]
def state3 : List Endpoint := [⟨289, true, (138151/500000)⟩, ⟨278, true, (108047/500000)⟩, ⟨78, true, (139347/1000000)⟩, ⟨168, true, (47199/250000)⟩, ⟨568, true, (106799/1000000)⟩, ⟨68, true, (56069/500000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨578, true, (93023/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [107, 5, 80], ⟨38, true, (149069/500000)⟩⟩, ⟨.polynomial 32, [103, 3, 8], ⟨58, true, (32537/100000)⟩⟩, ⟨.polynomial 33, [98, 13, 89], ⟨234, true, (83343/250000)⟩⟩, ⟨.polynomial 34, [46, 21, 75], ⟨347, false, (131927/200000)⟩⟩, ⟨.polynomial 35, [91, 85, 14], ⟨347, true, (78233/250000)⟩⟩, ⟨.polynomial 36, [92, 84, 14], ⟨349, true, (41227/125000)⟩⟩, ⟨.polynomial 37, [31, 86, 9], ⟨138, true, (78281/200000)⟩⟩, ⟨.polynomial 38, [88, 87, 22], ⟨378, true, (69763/250000)⟩⟩]
def state4 : List Endpoint := [⟨378, true, (69763/250000)⟩, ⟨138, true, (78281/200000)⟩, ⟨349, true, (41227/125000)⟩, ⟨347, true, (78233/250000)⟩, ⟨347, false, (131927/200000)⟩, ⟨234, true, (83343/250000)⟩, ⟨58, true, (32537/100000)⟩, ⟨38, true, (149069/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [88, 87, 22], ⟨389, true, (295937/1000000)⟩⟩, ⟨.polynomial 40, [81, 17, 70], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 41, [78, 17, 71], ⟨158, true, (279023/1000000)⟩⟩, ⟨.polynomial 42, [10, 48], ⟨37, true, (126051/1000000)⟩⟩, ⟨.polynomial 43, [116, 65], ⟨15, true, (401/4000)⟩⟩, ⟨.polynomial 44, [106, 58], ⟨249, true, (241227/1000000)⟩⟩, ⟨.polynomial 45, [9, 58], ⟨357, true, (34197/200000)⟩⟩, ⟨.polynomial 46, [5, 47], ⟨489, true, (97267/1000000)⟩⟩]
def state5 : List Endpoint := [⟨489, true, (97267/1000000)⟩, ⟨357, true, (34197/200000)⟩, ⟨249, true, (241227/1000000)⟩, ⟨15, true, (401/4000)⟩, ⟨37, true, (126051/1000000)⟩, ⟨158, true, (279023/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨389, true, (295937/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨489, true, (97267/1000000)⟩, ⟨357, true, (34197/200000)⟩, ⟨249, true, (241227/1000000)⟩, ⟨15, true, (401/4000)⟩, ⟨37, true, (126051/1000000)⟩, ⟨158, true, (279023/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨389, true, (295937/1000000)⟩, ⟨378, true, (69763/250000)⟩, ⟨138, true, (78281/200000)⟩, ⟨349, true, (41227/125000)⟩, ⟨347, true, (78233/250000)⟩, ⟨347, false, (131927/200000)⟩, ⟨234, true, (83343/250000)⟩, ⟨58, true, (32537/100000)⟩, ⟨38, true, (149069/500000)⟩, ⟨289, true, (138151/500000)⟩, ⟨278, true, (108047/500000)⟩, ⟨78, true, (139347/1000000)⟩, ⟨168, true, (47199/250000)⟩, ⟨568, true, (106799/1000000)⟩, ⟨68, true, (56069/500000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨246, true, (36843/250000)⟩, ⟨137, true, (6193/50000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (96093/1000000)⟩, ⟨13, true, (108601/1000000)⟩, ⟨48, true, (34821/250000)⟩, ⟨358, true, (50219/500000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨149, false, (464017/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010827517/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨34, true, (86487107579219/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 34, 35, 36, 37, 40, 44, 47, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 77, 78, 79, 81, 82, 84, 86, 88, 89, 90, 91, 93, 95, 96, 97, 99, 101, 103, 104, 105, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 127, 128, 129, 130] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [13], ⟨123, true, (83343/250000)⟩⟩, ⟨.polynomial 48, [72], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 49, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 50, [], ⟨348, false, (249/1000)⟩⟩, ⟨.polynomial 51, [], ⟨458, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, false⟩, [54, 71, 26, 92, 55, 52], ⟨56, false, (731437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [55, 72, 27, 93, 54, 52], ⟨69, false, (724021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [56, 73, 28, 94, 93, 79, 69], ⟨456, true, (12987/100000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (12987/100000)⟩, ⟨69, false, (724021/1000000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (83343/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [56, 72, 87, 12, 22, 37, 63], ⟨578, true, (119571/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [3, 65, 89, 92, 90, 66, 63], ⟨179, true, (116649/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [57, 1, 28, 93, 59, 46], ⟨378, false, (121689/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 63, 90, 91, 97, 3, 72], ⟨457, true, (121627/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [5, 64, 91, 92, 26, 32, 67], ⟨578, true, (6231/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [56, 79, 86, 91, 105, 102, 41], ⟨46, true, (96633/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [57, 80, 87, 92, 105, 102, 28], ⟨56, true, (43387/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 3,1, false⟩, [58, 81, 88, 93, 14, 50], ⟨136, false, (305339/1000000)⟩⟩]
def state7 : List Endpoint := [⟨136, false, (305339/1000000)⟩, ⟨56, true, (43387/125000)⟩, ⟨46, true, (96633/500000)⟩, ⟨578, true, (6231/50000)⟩, ⟨457, true, (121627/1000000)⟩, ⟨378, false, (121689/250000)⟩, ⟨179, true, (116649/1000000)⟩, ⟨578, true, (119571/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [59, 82, 89, 94, 91, 87, 22], ⟨146, true, (22039/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [60, 83, 90, 95, 19, 27, 17], ⟨469, true, (36359/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [61, 84, 91, 96, 92, 19, 5], ⟨567, true, (58803/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [62, 85, 92, 97, 45, 43, 72], ⟨167, true, (50311/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [63, 86, 93, 98, 37, 28], ⟨678, true, (111163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [64, 87, 94, 99, 37, 28], ⟨689, true, (12847/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [63, 80, 48, 96, 45, 14, 5], ⟨467, true, (166831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [62, 83, 47, 34, 116, 115, 113], ⟨27, true, (104509/1000000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (104509/1000000)⟩, ⟨467, true, (166831/1000000)⟩, ⟨689, true, (12847/100000)⟩, ⟨678, true, (111163/1000000)⟩, ⟨167, true, (50311/500000)⟩, ⟨567, true, (58803/500000)⟩, ⟨469, true, (36359/200000)⟩, ⟨146, true, (22039/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [36, 1, 91, 94, 117, 116, 0], ⟨26, true, (21221/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [37, 2, 92, 95, 52, 110, 107], ⟨16, true, (123169/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [38, 3, 93, 96, 97, 50], ⟨136, true, (115307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,1, true⟩, [65, 9, 92, 97, 64, 25, 84], ⟨156, false, (703013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 1,9, false⟩, [66, 10, 93, 98, 62, 60], ⟨169, false, (293407/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [66, 87, 53, 30, 98, 91, 35], ⟨478, true, (133149/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 1,8, false⟩, [19, 9, 96, 97, 65, 83], ⟨168, false, (51071/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [64, 84, 1, 91, 44, 30, 108], ⟨237, true, (295329/1000000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (295329/1000000)⟩, ⟨168, false, (51071/125000)⟩, ⟨478, true, (133149/1000000)⟩, ⟨169, false, (293407/500000)⟩, ⟨156, false, (703013/1000000)⟩, ⟨136, true, (115307/1000000)⟩, ⟨16, true, (123169/1000000)⟩, ⟨26, true, (21221/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [65, 85, 2, 92, 71, 101], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [66, 86, 3, 93, 104, 42], ⟨137, true, (16757/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,5, true⟩, [67, 87, 4, 94, 32, 29], ⟨457, false, (261167/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 15, 16, 93, 126, 125, 10], ⟨27, true, (24271/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [67, 89, 23, 94, 21, 10, 57], ⟨67, true, (140271/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [8, 89, 27, 17, 42, 57, 92], ⟨578, true, (15653/125000)⟩⟩, ⟨.polynomial 52, [2, 121, 112], ⟨25, true, (61471/200000)⟩⟩, ⟨.polynomial 53, [126, 25, 109], ⟨34, true, (189633/500000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (189633/500000)⟩, ⟨25, true, (61471/200000)⟩, ⟨578, true, (15653/125000)⟩, ⟨67, true, (140271/1000000)⟩, ⟨27, true, (24271/200000)⟩, ⟨457, false, (261167/1000000)⟩, ⟨137, true, (16757/125000)⟩, ⟨347, false, (1297/2000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨34, true, (189633/500000)⟩, ⟨25, true, (61471/200000)⟩, ⟨578, true, (15653/125000)⟩, ⟨67, true, (140271/1000000)⟩, ⟨27, true, (24271/200000)⟩, ⟨457, false, (261167/1000000)⟩, ⟨137, true, (16757/125000)⟩, ⟨347, false, (1297/2000)⟩, ⟨237, true, (295329/1000000)⟩, ⟨168, false, (51071/125000)⟩, ⟨478, true, (133149/1000000)⟩, ⟨156, false, (703013/1000000)⟩, ⟨136, true, (115307/1000000)⟩, ⟨467, true, (166831/1000000)⟩, ⟨689, true, (12847/100000)⟩, ⟨678, true, (111163/1000000)⟩, ⟨167, true, (50311/500000)⟩, ⟨567, true, (58803/500000)⟩, ⟨146, true, (22039/50000)⟩, ⟨136, false, (305339/1000000)⟩, ⟨457, true, (121627/1000000)⟩, ⟨378, false, (121689/250000)⟩, ⟨179, true, (116649/1000000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (83343/250000)⟩, ⟨357, true, (34197/200000)⟩, ⟨15, true, (401/4000)⟩, ⟨234, true, (83343/250000)⟩, ⟨38, true, (149069/500000)⟩, ⟨278, true, (108047/500000)⟩, ⟨78, true, (139347/1000000)⟩, ⟨168, true, (47199/250000)⟩, ⟨568, true, (106799/1000000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨358, true, (50219/500000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 18, 19, 20, 21, 23, 24, 28, 29, 30, 34, 35, 36, 37, 38, 39, 41, 43, 53, 55, 57, 58, 59, 60, 62, 65, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 121, 122, 123, 124, 125, 127, 128, 130, 132, 133] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [85, 84, 20], ⟨45, true, (307627/1000000)⟩⟩, ⟨.polynomial 55, [85, 35, 3], ⟨58, true, (357571/1000000)⟩⟩, ⟨.polynomial 56, [76, 73, 15], ⟨347, true, (352831/1000000)⟩⟩, ⟨.polynomial 57, [15, 73, 38], ⟨138, true, (397103/1000000)⟩⟩, ⟨.polynomial 58, [10, 72, 26], ⟨139, true, (68741/200000)⟩⟩, ⟨.polynomial 59, [76, 75, 20], ⟨378, true, (297163/1000000)⟩⟩, ⟨.polynomial 60, [76, 75, 20], ⟨389, true, (31447/100000)⟩⟩, ⟨.polynomial 61, [71, 17, 67], ⟨148, true, (319149/1000000)⟩⟩]
def state11 : List Endpoint := [⟨148, true, (319149/1000000)⟩, ⟨389, true, (31447/100000)⟩, ⟨378, true, (297163/1000000)⟩, ⟨139, true, (68741/200000)⟩, ⟨138, true, (397103/1000000)⟩, ⟨347, true, (352831/1000000)⟩, ⟨58, true, (357571/1000000)⟩, ⟨45, true, (307627/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [70, 10, 68], ⟨158, true, (38903/125000)⟩⟩, ⟨.polynomial 63, [25, 31, 68], ⟨169, true, (310271/1000000)⟩⟩, ⟨.polynomial 64, [70, 32, 47], ⟨189, true, (38101/125000)⟩⟩, ⟨.polynomial 65, [102, 9, 12, 43, 68], ⟨28, true, (71243/500000)⟩⟩, ⟨.polynomial 66, [103, 51, 100, 93, 68], ⟨235, true, (70679/250000)⟩⟩, ⟨.polynomial 67, [21, 83, 94, 84, 34], ⟨236, true, (109731/1000000)⟩⟩, ⟨.polynomial 68, [89, 85, 88, 20, 21], ⟨136, true, (118749/1000000)⟩⟩, ⟨.polynomial 6, [15, 7, 101, 88, 62], ⟨48, true, (167701/1000000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (167701/1000000)⟩, ⟨136, true, (118749/1000000)⟩, ⟨236, true, (109731/1000000)⟩, ⟨235, true, (70679/250000)⟩, ⟨28, true, (71243/500000)⟩, ⟨189, true, (38101/125000)⟩, ⟨169, true, (310271/1000000)⟩, ⟨158, true, (38903/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 7, [47, 8, 95, 89, 63], ⟨248, true, (178257/1000000)⟩⟩, ⟨.polynomial 69, [83, 55, 82, 9, 44], ⟨489, true, (32831/250000)⟩⟩, ⟨.polynomial 70, [17, 79, 48, 83, 45], ⟨59, true, (61981/500000)⟩⟩, ⟨.polynomial 8, [95, 80, 91, 84, 46], ⟨359, true, (200427/1000000)⟩⟩, ⟨.polynomial 71, [86, 81, 85, 11, 47], ⟨589, true, (30713/250000)⟩⟩, ⟨.polynomial 9, [110, 96, 107, 49, 70], ⟨13, true, (179753/1000000)⟩⟩, ⟨.polynomial 72, [50, 40, 101, 7, 69], ⟨126, true, (48053/200000)⟩⟩, ⟨.polynomial 73, [51, 87, 102, 29, 70], ⟨127, true, (29337/250000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (29337/250000)⟩, ⟨126, true, (48053/200000)⟩, ⟨13, true, (179753/1000000)⟩, ⟨589, true, (30713/250000)⟩, ⟨359, true, (200427/1000000)⟩, ⟨59, true, (61981/500000)⟩, ⟨489, true, (32831/250000)⟩, ⟨248, true, (178257/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 11, [99, 85, 19, 91, 70], ⟨149, true, (122067/1000000)⟩⟩, ⟨.polynomial 12, [100, 85, 21, 89, 67], ⟨137, true, (134759/1000000)⟩⟩, ⟨.polynomial 74, [100, 16, 95, 44, 45], ⟨469, true, (114377/500000)⟩⟩, ⟨.polynomial 75, [97, 17, 96, 62, 46], ⟨689, true, (30401/200000)⟩⟩, ⟨.polynomial 76, [113, 57, 112, 25, 33], ⟨37, true, (186527/1000000)⟩⟩, ⟨.polynomial 15, [106, 23, 62, 99, 79], ⟨678, true, (115229/1000000)⟩⟩, ⟨.polynomial 77, [24, 11, 23, 114, 98, 28, 87], ⟨789, true, (56667/500000)⟩⟩, ⟨.polynomial 78, [92, 116, 6, 115, 96, 114, 58], ⟨79, true, (23407/250000)⟩⟩]
def state14 : List Endpoint := [⟨79, true, (23407/250000)⟩, ⟨789, true, (56667/500000)⟩, ⟨678, true, (115229/1000000)⟩, ⟨37, true, (186527/1000000)⟩, ⟨689, true, (30401/200000)⟩, ⟨469, true, (114377/500000)⟩, ⟨137, true, (134759/1000000)⟩, ⟨149, true, (122067/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [107, 109, 24, 18, 105, 9, 76], ⟨246, true, (176677/1000000)⟩⟩, ⟨.polynomial 20, [107, 66, 104, 16, 30, 110, 83], ⟨467, true, (83873/500000)⟩⟩, ⟨.polynomial 79, [98, 104, 94, 108, 26, 105, 53], ⟨478, true, (76929/500000)⟩⟩, ⟨.polynomial 80, [126, 55, 22, 120, 36, 32, 92], ⟨247, true, (166627/1000000)⟩⟩, ⟨.polynomial 81, [28, 65, 32, 56, 109, 98, 83], ⟨578, true, (12723/100000)⟩⟩, ⟨.polynomial 25, [128, 73, 125, 114, 38, 107, 88], ⟨68, true, (23469/200000)⟩⟩, ⟨.polynomial 26, [114, 0, 37, 108, 126, 101, 96], ⟨568, true, (110737/1000000)⟩⟩, ⟨.polynomial 27, [114, 116, 118, 109, 67, 102, 48], ⟨234, true, (355857/1000000)⟩⟩]
def state15 : List Endpoint := [⟨234, true, (355857/1000000)⟩, ⟨568, true, (110737/1000000)⟩, ⟨68, true, (23469/200000)⟩, ⟨578, true, (12723/100000)⟩, ⟨247, true, (166627/1000000)⟩, ⟨478, true, (76929/500000)⟩, ⟨467, true, (83873/500000)⟩, ⟨246, true, (176677/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨234, true, (355857/1000000)⟩, ⟨568, true, (110737/1000000)⟩, ⟨68, true, (23469/200000)⟩, ⟨578, true, (12723/100000)⟩, ⟨247, true, (166627/1000000)⟩, ⟨478, true, (76929/500000)⟩, ⟨467, true, (83873/500000)⟩, ⟨246, true, (176677/1000000)⟩, ⟨79, true, (23407/250000)⟩, ⟨789, true, (56667/500000)⟩, ⟨678, true, (115229/1000000)⟩, ⟨37, true, (186527/1000000)⟩, ⟨689, true, (30401/200000)⟩, ⟨469, true, (114377/500000)⟩, ⟨137, true, (134759/1000000)⟩, ⟨149, true, (122067/1000000)⟩, ⟨127, true, (29337/250000)⟩, ⟨13, true, (179753/1000000)⟩, ⟨589, true, (30713/250000)⟩, ⟨359, true, (200427/1000000)⟩, ⟨489, true, (32831/250000)⟩, ⟨48, true, (167701/1000000)⟩, ⟨136, true, (118749/1000000)⟩, ⟨236, true, (109731/1000000)⟩, ⟨28, true, (71243/500000)⟩, ⟨189, true, (38101/125000)⟩, ⟨169, true, (310271/1000000)⟩, ⟨389, true, (31447/100000)⟩, ⟨378, true, (297163/1000000)⟩, ⟨138, true, (397103/1000000)⟩, ⟨45, true, (307627/1000000)⟩, ⟨34, true, (189633/500000)⟩, ⟨25, true, (61471/200000)⟩, ⟨67, true, (140271/1000000)⟩, ⟨27, true, (24271/200000)⟩, ⟨347, false, (1297/2000)⟩, ⟨237, true, (295329/1000000)⟩, ⟨156, false, (703013/1000000)⟩, ⟨567, true, (58803/500000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (83343/250000)⟩, ⟨15, true, (401/4000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 26, 28, 29, 30, 33, 34, 36, 39, 40, 41, 43, 44, 47, 48, 51, 57, 63, 64, 65, 66, 67, 68, 70, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [80, 82, 84, 75, 44, 68, 57], ⟨168, true, (110147/500000)⟩⟩, ⟨.polynomial 28, [32, 66, 91, 29, 18, 6, 53], ⟨78, true, (83193/500000)⟩⟩, ⟨.polynomial 29, [2, 67, 86, 30, 46, 7, 54], ⟨278, true, (55599/200000)⟩⟩, ⟨.polynomial 30, [3, 28, 87, 30, 47, 23, 55], ⟨289, true, (366001/1000000)⟩⟩, ⟨.polynomial 82, [66, 15, 92], ⟨357, false, (74621/125000)⟩⟩, ⟨.polynomial 31, [96, 7, 80], ⟨38, true, (60669/200000)⟩⟩, ⟨.polynomial 32, [94, 4, 9], ⟨58, true, (48327/125000)⟩⟩, ⟨.polynomial 33, [30, 14, 86], ⟨234, true, (23713/62500)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (23713/62500)⟩, ⟨58, true, (48327/125000)⟩, ⟨38, true, (60669/200000)⟩, ⟨357, false, (74621/125000)⟩, ⟨289, true, (366001/1000000)⟩, ⟨278, true, (55599/200000)⟩, ⟨78, true, (83193/500000)⟩, ⟨168, true, (110147/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 83, [31, 90, 83], ⟨238, true, (295731/1000000)⟩⟩, ⟨.polynomial 84, [61, 50, 38], ⟨148, false, (91049/125000)⟩⟩, ⟨.polynomial 35, [89, 86, 16], ⟨347, true, (176873/500000)⟩⟩, ⟨.polynomial 36, [90, 85, 24], ⟨349, true, (207377/500000)⟩⟩, ⟨.polynomial 37, [34, 87, 11], ⟨138, true, (432043/1000000)⟩⟩, ⟨.polynomial 38, [89, 88, 23], ⟨378, true, (301229/1000000)⟩⟩, ⟨.polynomial 39, [89, 88, 26], ⟨389, true, (67601/200000)⟩⟩, ⟨.polynomial 40, [84, 20, 80], ⟨148, true, (169929/500000)⟩⟩]
def state17 : List Endpoint := [⟨148, true, (169929/500000)⟩, ⟨389, true, (67601/200000)⟩, ⟨378, true, (301229/1000000)⟩, ⟨138, true, (432043/1000000)⟩, ⟨349, true, (207377/500000)⟩, ⟨347, true, (176873/500000)⟩, ⟨148, false, (91049/125000)⟩, ⟨238, true, (295731/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 85, [52, 58], ⟨37, true, (44689/200000)⟩⟩, ⟨.polynomial 86, [3, 12], ⟨358, true, (125447/1000000)⟩⟩, ⟨.polynomial 45, [7, 71], ⟨357, true, (38657/200000)⟩⟩, ⟨.polynomial 47, [11], ⟨123, true, (23713/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [82, 1, 108, 3, 81, 70], ⟨378, false, (477363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [82, 96, 23, 112, 81, 79], ⟨69, false, (180919/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [83, 97, 24, 113, 52, 103, 93], ⟨456, true, (13489/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [83, 96, 31, 6, 16, 5, 41], ⟨578, true, (152367/1000000)⟩⟩]
def state18 : List Endpoint := [⟨578, true, (152367/1000000)⟩, ⟨456, true, (13489/100000)⟩, ⟨69, false, (180919/250000)⟩, ⟨378, false, (477363/1000000)⟩, ⟨123, true, (23713/62500)⟩, ⟨357, true, (38657/200000)⟩, ⟨358, true, (125447/1000000)⟩, ⟨37, true, (44689/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [63, 62, 57, 112, 110, 90, 50], ⟨179, true, (193/1600)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 89, 33, 58, 55, 2, 95], ⟨457, true, (126001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [81, 101, 108, 49, 120, 57, 47], ⟨46, true, (216713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [82, 102, 109, 50, 61, 10, 25], ⟨67, true, (156203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 3,1, false⟩, [83, 103, 110, 51, 8, 77], ⟨136, false, (73751/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [84, 104, 111, 52, 113, 109, 13], ⟨146, true, (115849/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [85, 105, 112, 53, 34, 19, 35], ⟨467, true, (126/625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [86, 106, 113, 54, 114, 12, 7], ⟨567, true, (3281/25000)⟩⟩]
def state19 : List Endpoint := [⟨567, true, (3281/25000)⟩, ⟨467, true, (126/625)⟩, ⟨146, true, (115849/250000)⟩, ⟨136, false, (73751/250000)⟩, ⟨67, true, (156203/1000000)⟩, ⟨46, true, (216713/1000000)⟩, ⟨457, true, (126001/1000000)⟩, ⟨179, true, (193/1600)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [87, 107, 114, 55, 48, 46, 97], ⟨167, true, (107841/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [88, 108, 115, 56, 30, 19], ⟨678, true, (130039/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [89, 109, 116, 57, 30, 19], ⟨689, true, (158053/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [87, 5, 57, 114, 23, 50], ⟨469, true, (232229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [88, 105, 50, 25, 55, 106, 102], ⟨579, true, (52199/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [72, 6, 113, 116, 117, 51], ⟨136, true, (2377/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [89, 105, 52, 19, 133, 70, 131], ⟨27, true, (31489/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [18, 5, 114, 115, 134, 0, 63], ⟨26, true, (109061/1000000)⟩⟩]
def state20 : List Endpoint := [⟨26, true, (109061/1000000)⟩, ⟨27, true, (31489/250000)⟩, ⟨136, true, (2377/20000)⟩, ⟨579, true, (52199/500000)⟩, ⟨469, true, (232229/1000000)⟩, ⟨689, true, (158053/1000000)⟩, ⟨678, true, (130039/1000000)⟩, ⟨167, true, (107841/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨26, true, (109061/1000000)⟩, ⟨136, true, (2377/20000)⟩, ⟨579, true, (52199/500000)⟩, ⟨469, true, (232229/1000000)⟩, ⟨689, true, (158053/1000000)⟩, ⟨678, true, (130039/1000000)⟩, ⟨167, true, (107841/1000000)⟩, ⟨567, true, (3281/25000)⟩, ⟨467, true, (126/625)⟩, ⟨146, true, (115849/250000)⟩, ⟨136, false, (73751/250000)⟩, ⟨67, true, (156203/1000000)⟩, ⟨46, true, (216713/1000000)⟩, ⟨457, true, (126001/1000000)⟩, ⟨179, true, (193/1600)⟩, ⟨578, true, (152367/1000000)⟩, ⟨378, false, (477363/1000000)⟩, ⟨123, true, (23713/62500)⟩, ⟨358, true, (125447/1000000)⟩, ⟨37, true, (44689/200000)⟩, ⟨148, true, (169929/500000)⟩, ⟨138, true, (432043/1000000)⟩, ⟨148, false, (91049/125000)⟩, ⟨238, true, (295731/1000000)⟩, ⟨234, true, (23713/62500)⟩, ⟨38, true, (60669/200000)⟩, ⟨278, true, (55599/200000)⟩, ⟨78, true, (83193/500000)⟩, ⟨168, true, (110147/500000)⟩, ⟨568, true, (110737/1000000)⟩, ⟨68, true, (23469/200000)⟩, ⟨478, true, (76929/500000)⟩, ⟨246, true, (176677/1000000)⟩, ⟨789, true, (56667/500000)⟩, ⟨149, true, (122067/1000000)⟩, ⟨13, true, (179753/1000000)⟩, ⟨25, true, (61471/200000)⟩, ⟨237, true, (295329/1000000)⟩, ⟨156, false, (703013/1000000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (401/4000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 27, 30, 31, 32, 34, 37, 38, 39, 41, 42, 45, 47, 49, 55, 57, 72, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [16, 5, 74, 75, 19, 25], ⟨36, true, (102629/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [17, 6, 75, 76, 38, 24], ⟨236, true, (2303/20000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [24, 66, 33, 70, 26, 19, 25], ⟨237, true, (324089/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [25, 67, 34, 71, 82, 24], ⟨137, true, (143771/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [42, 10, 11, 70, 40, 95, 4], ⟨27, true, (64003/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 69, 20, 71, 95, 40, 30], ⟨37, true, (233801/1000000)⟩⟩, ⟨.polynomial 52, [1, 93, 88], ⟨25, true, (157003/500000)⟩⟩, ⟨.polynomial 53, [6, 19, 85], ⟨34, true, (206171/500000)⟩⟩]
def state21 : List Endpoint := [⟨34, true, (206171/500000)⟩, ⟨25, true, (157003/500000)⟩, ⟨37, true, (233801/1000000)⟩, ⟨27, true, (64003/500000)⟩, ⟨137, true, (143771/1000000)⟩, ⟨237, true, (324089/1000000)⟩, ⟨236, true, (2303/20000)⟩, ⟨36, true, (102629/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 87, [69, 2, 95], ⟨357, false, (274847/500000)⟩⟩, ⟨.polynomial 88, [8, 39, 83], ⟨38, true, (156487/500000)⟩⟩, ⟨.polynomial 54, [98, 97, 23], ⟨45, true, (312001/1000000)⟩⟩, ⟨.polynomial 55, [98, 38, 26], ⟨58, true, (411753/1000000)⟩⟩, ⟨.polynomial 89, [10, 44, 90], ⟨234, true, (384827/1000000)⟩⟩, ⟨.polynomial 0, [11, 94, 87], ⟨238, true, (6023/20000)⟩⟩, ⟨.polynomial 90, [65, 10, 82], ⟨347, false, (159931/250000)⟩⟩, ⟨.polynomial 56, [93, 90, 23], ⟨347, true, (969/2500)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (969/2500)⟩, ⟨347, false, (159931/250000)⟩, ⟨238, true, (6023/20000)⟩, ⟨234, true, (384827/1000000)⟩, ⟨58, true, (411753/1000000)⟩, ⟨45, true, (312001/1000000)⟩, ⟨38, true, (156487/500000)⟩, ⟨357, false, (274847/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 91, [94, 89, 19], ⟨349, true, (418229/1000000)⟩⟩, ⟨.polynomial 57, [18, 91, 45], ⟨138, true, (27009/62500)⟩⟩, ⟨.polynomial 58, [14, 90, 32], ⟨139, true, (89349/250000)⟩⟩, ⟨.polynomial 59, [94, 93, 24], ⟨378, true, (316039/1000000)⟩⟩, ⟨.polynomial 60, [94, 93, 24], ⟨389, true, (344053/1000000)⟩⟩, ⟨.polynomial 62, [87, 36, 85], ⟨158, true, (338367/1000000)⟩⟩, ⟨.polynomial 63, [28, 36, 85], ⟨169, true, (160733/500000)⟩⟩, ⟨.polynomial 64, [87, 37, 56], ⟨189, true, (326959/1000000)⟩⟩]
def state23 : List Endpoint := [⟨189, true, (326959/1000000)⟩, ⟨169, true, (160733/500000)⟩, ⟨158, true, (338367/1000000)⟩, ⟨389, true, (344053/1000000)⟩, ⟨378, true, (316039/1000000)⟩, ⟨139, true, (89349/250000)⟩, ⟨138, true, (27009/62500)⟩, ⟨349, true, (418229/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [116, 12, 17, 14, 85], ⟨28, true, (38953/250000)⟩⟩, ⟨.polynomial 92, [117, 109, 18, 12, 80], ⟨24, true, (181927/1000000)⟩⟩, ⟨.polynomial 66, [118, 44, 116, 12, 86], ⟨235, true, (15399/50000)⟩⟩, ⟨.polynomial 93, [21, 101, 17, 102, 43], ⟨36, true, (53261/500000)⟩⟩, ⟨.polynomial 94, [45, 7, 14, 9, 76], ⟨239, true, (21573/62500)⟩⟩, ⟨.polynomial 67, [26, 103, 15, 104, 45], ⟨236, true, (121809/1000000)⟩⟩, ⟨.polynomial 68, [109, 105, 108, 26, 15], ⟨136, true, (121791/1000000)⟩⟩, ⟨.polynomial 6, [23, 51, 120, 108, 82], ⟨48, true, (189487/1000000)⟩⟩]
def state24 : List Endpoint := [⟨48, true, (189487/1000000)⟩, ⟨136, true, (121791/1000000)⟩, ⟨236, true, (121809/1000000)⟩, ⟨239, true, (21573/62500)⟩, ⟨36, true, (53261/500000)⟩, ⟨235, true, (15399/50000)⟩, ⟨24, true, (181927/1000000)⟩, ⟨28, true, (38953/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 7, [19, 52, 115, 109, 83], ⟨248, true, (41217/200000)⟩⟩, ⟨.polynomial 69, [103, 67, 102, 53, 76], ⟨489, true, (35097/250000)⟩⟩, ⟨.polynomial 70, [23, 99, 78, 103, 77], ⟨59, true, (125291/1000000)⟩⟩, ⟨.polynomial 71, [105, 100, 104, 13, 78], ⟨589, true, (131101/1000000)⟩⟩, ⟨.polynomial 9, [127, 115, 125, 53, 89], ⟨13, true, (194407/1000000)⟩⟩, ⟨.polynomial 72, [54, 46, 120, 6, 88], ⟨126, true, (137533/500000)⟩⟩, ⟨.polynomial 11, [117, 103, 19, 109, 88], ⟨149, true, (30999/250000)⟩⟩, ⟨.polynomial 12, [118, 103, 21, 107, 61], ⟨137, true, (17973/125000)⟩⟩]
def state25 : List Endpoint := [⟨137, true, (17973/125000)⟩, ⟨149, true, (30999/250000)⟩, ⟨126, true, (137533/500000)⟩, ⟨13, true, (194407/1000000)⟩, ⟨589, true, (131101/1000000)⟩, ⟨59, true, (125291/1000000)⟩, ⟨489, true, (35097/250000)⟩, ⟨248, true, (41217/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨137, true, (17973/125000)⟩, ⟨149, true, (30999/250000)⟩, ⟨126, true, (137533/500000)⟩, ⟨13, true, (194407/1000000)⟩, ⟨589, true, (131101/1000000)⟩, ⟨59, true, (125291/1000000)⟩, ⟨489, true, (35097/250000)⟩, ⟨248, true, (41217/200000)⟩, ⟨48, true, (189487/1000000)⟩, ⟨136, true, (121791/1000000)⟩, ⟨236, true, (121809/1000000)⟩, ⟨239, true, (21573/62500)⟩, ⟨36, true, (53261/500000)⟩, ⟨235, true, (15399/50000)⟩, ⟨24, true, (181927/1000000)⟩, ⟨28, true, (38953/250000)⟩, ⟨189, true, (326959/1000000)⟩, ⟨169, true, (160733/500000)⟩, ⟨389, true, (344053/1000000)⟩, ⟨378, true, (316039/1000000)⟩, ⟨138, true, (27009/62500)⟩, ⟨349, true, (418229/1000000)⟩, ⟨347, true, (969/2500)⟩, ⟨238, true, (6023/20000)⟩, ⟨234, true, (384827/1000000)⟩, ⟨58, true, (411753/1000000)⟩, ⟨45, true, (312001/1000000)⟩, ⟨357, false, (274847/500000)⟩, ⟨34, true, (206171/500000)⟩, ⟨25, true, (157003/500000)⟩, ⟨27, true, (64003/500000)⟩, ⟨237, true, (324089/1000000)⟩, ⟨579, true, (52199/500000)⟩, ⟨567, true, (3281/25000)⟩, ⟨146, true, (115849/250000)⟩, ⟨136, false, (73751/250000)⟩, ⟨67, true, (156203/1000000)⟩, ⟨46, true, (216713/1000000)⟩, ⟨457, true, (126001/1000000)⟩, ⟨578, true, (152367/1000000)⟩, ⟨123, true, (23713/62500)⟩, ⟨148, true, (169929/500000)⟩, ⟨278, true, (55599/200000)⟩, ⟨168, true, (110147/500000)⟩, ⟨568, true, (110737/1000000)⟩, ⟨156, false, (703013/1000000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (401/4000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 35, 37, 42, 47, 49, 50, 51, 52, 53, 55, 57, 60, 66, 68, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 74, [84, 17, 79, 34, 35], ⟨469, true, (247427/1000000)⟩⟩, ⟨.polynomial 15, [88, 20, 43, 81, 61], ⟨678, true, (133363/1000000)⟩⟩, ⟨.polynomial 95, [26, 7, 23, 31, 13, 28, 69], ⟨249, true, (81927/250000)⟩⟩, ⟨.polynomial 96, [43, 96, 3, 32, 34, 54, 70], ⟨127, true, (25767/200000)⟩⟩, ⟨.polynomial 77, [23, 9, 22, 97, 82, 29, 71], ⟨789, true, (12537/100000)⟩⟩, ⟨.polynomial 78, [76, 99, 6, 98, 80, 97, 55], ⟨79, true, (47107/500000)⟩⟩, ⟨.polynomial 19, [91, 93, 47, 16, 89, 8, 61], ⟨246, true, (19061/100000)⟩⟩, ⟨.polynomial 97, [93, 22, 33, 30, 103, 14, 75], ⟨258, true, (266467/1000000)⟩⟩]
def state26 : List Endpoint := [⟨258, true, (266467/1000000)⟩, ⟨246, true, (19061/100000)⟩, ⟨79, true, (47107/500000)⟩, ⟨789, true, (12537/100000)⟩, ⟨127, true, (25767/200000)⟩, ⟨249, true, (81927/250000)⟩, ⟨678, true, (133363/1000000)⟩, ⟨469, true, (247427/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 98, [51, 29, 24, 92, 25, 91, 66], ⟨689, true, (43479/250000)⟩⟩, ⟨.polynomial 79, [83, 89, 79, 93, 50, 90, 44], ⟨478, true, (10361/62500)⟩⟩, ⟨.polynomial 80, [108, 48, 23, 104, 39, 32, 77], ⟨247, true, (36981/200000)⟩⟩, ⟨.polynomial 25, [109, 55, 107, 98, 40, 91, 72], ⟨68, true, (29663/250000)⟩⟩, ⟨.polynomial 26, [98, 0, 38, 92, 108, 85, 80], ⟨568, true, (55707/500000)⟩⟩, ⟨.polynomial 27, [98, 100, 102, 93, 53, 86, 75], ⟨168, true, (226781/1000000)⟩⟩, ⟨.polynomial 28, [42, 84, 109, 33, 17, 4, 72], ⟨78, true, (566/3125)⟩⟩, ⟨.polynomial 29, [39, 85, 104, 34, 55, 5, 73], ⟨278, true, (305851/1000000)⟩⟩]
def state27 : List Endpoint := [⟨278, true, (305851/1000000)⟩, ⟨78, true, (566/3125)⟩, ⟨168, true, (226781/1000000)⟩, ⟨568, true, (55707/500000)⟩, ⟨68, true, (29663/250000)⟩, ⟨247, true, (36981/200000)⟩, ⟨478, true, (10361/62500)⟩, ⟨689, true, (43479/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 99, [65, 113, 56], ⟨13, true, (13963/62500)⟩⟩, ⟨.polynomial 100, [29, 54, 101], ⟨34, true, (83247/200000)⟩⟩, ⟨.polynomial 31, [30, 6, 98], ⟨38, true, (159087/500000)⟩⟩, ⟨.polynomial 32, [112, 4, 58], ⟨58, true, (426487/1000000)⟩⟩, ⟨.polynomial 33, [30, 13, 104], ⟨234, true, (405419/1000000)⟩⟩, ⟨.polynomial 83, [31, 108, 101], ⟨238, true, (307809/1000000)⟩⟩, ⟨.polynomial 34, [80, 22, 96], ⟨347, false, (639711/1000000)⟩⟩, ⟨.polynomial 84, [81, 71, 43], ⟨148, false, (693351/1000000)⟩⟩]
def state28 : List Endpoint := [⟨148, false, (693351/1000000)⟩, ⟨347, false, (639711/1000000)⟩, ⟨238, true, (307809/1000000)⟩, ⟨234, true, (405419/1000000)⟩, ⟨58, true, (426487/1000000)⟩, ⟨38, true, (159087/500000)⟩, ⟨34, true, (83247/200000)⟩, ⟨13, true, (13963/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [108, 103, 23], ⟨349, true, (433427/1000000)⟩⟩, ⟨.polynomial 37, [34, 105, 11], ⟨138, true, (110393/250000)⟩⟩, ⟨.polynomial 38, [107, 106, 24], ⟨378, true, (319363/1000000)⟩⟩, ⟨.polynomial 39, [107, 106, 18], ⟨389, true, (89979/250000)⟩⟩, ⟨.polynomial 40, [102, 18, 98], ⟨148, true, (10993/31250)⟩⟩, ⟨.polynomial 85, [60, 78], ⟨37, true, (49041/200000)⟩⟩, ⟨.polynomial 101, [70, 82], ⟨126, true, (294757/1000000)⟩⟩, ⟨.polynomial 86, [4, 58], ⟨358, true, (147757/1000000)⟩⟩]
def state29 : List Endpoint := [⟨358, true, (147757/1000000)⟩, ⟨126, true, (294757/1000000)⟩, ⟨37, true, (49041/200000)⟩, ⟨148, true, (10993/31250)⟩, ⟨389, true, (89979/250000)⟩, ⟨378, true, (319363/1000000)⟩, ⟨138, true, (110393/250000)⟩, ⟨349, true, (433427/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [54, 91], ⟨357, true, (211783/1000000)⟩⟩, ⟨.polynomial 47, [12], ⟨123, true, (405419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [101, 1, 127, 4, 100, 90], ⟨378, false, (474933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [101, 115, 23, 47, 100, 98], ⟨69, false, (72359/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [102, 116, 24, 48, 62, 122, 112], ⟨456, true, (27137/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [102, 115, 31, 7, 17, 5, 41], ⟨578, true, (1657/10000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [84, 71, 74, 131, 129, 109, 55], ⟨179, true, (1907/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 108, 33, 75, 65, 2, 114], ⟨457, true, (25341/200000)⟩⟩]
def state30 : List Endpoint := [⟨457, true, (25341/200000)⟩, ⟨179, true, (1907/15625)⟩, ⟨578, true, (1657/10000)⟩, ⟨456, true, (27137/200000)⟩, ⟨69, false, (72359/100000)⟩, ⟨378, false, (474933/1000000)⟩, ⟨123, true, (405419/1000000)⟩, ⟨357, true, (211783/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨457, true, (25341/200000)⟩, ⟨179, true, (1907/15625)⟩, ⟨578, true, (1657/10000)⟩, ⟨378, false, (474933/1000000)⟩, ⟨123, true, (405419/1000000)⟩, ⟨357, true, (211783/1000000)⟩, ⟨358, true, (147757/1000000)⟩, ⟨126, true, (294757/1000000)⟩, ⟨37, true, (49041/200000)⟩, ⟨148, true, (10993/31250)⟩, ⟨389, true, (89979/250000)⟩, ⟨378, true, (319363/1000000)⟩, ⟨138, true, (110393/250000)⟩, ⟨349, true, (433427/1000000)⟩, ⟨148, false, (693351/1000000)⟩, ⟨347, false, (639711/1000000)⟩, ⟨238, true, (307809/1000000)⟩, ⟨234, true, (405419/1000000)⟩, ⟨38, true, (159087/500000)⟩, ⟨34, true, (83247/200000)⟩, ⟨13, true, (13963/62500)⟩, ⟨278, true, (305851/1000000)⟩, ⟨78, true, (566/3125)⟩, ⟨168, true, (226781/1000000)⟩, ⟨568, true, (55707/500000)⟩, ⟨68, true, (29663/250000)⟩, ⟨247, true, (36981/200000)⟩, ⟨478, true, (10361/62500)⟩, ⟨258, true, (266467/1000000)⟩, ⟨246, true, (19061/100000)⟩, ⟨789, true, (12537/100000)⟩, ⟨127, true, (25767/200000)⟩, ⟨249, true, (81927/250000)⟩, ⟨137, true, (17973/125000)⟩, ⟨149, true, (30999/250000)⟩, ⟨489, true, (35097/250000)⟩, ⟨48, true, (189487/1000000)⟩, ⟨236, true, (121809/1000000)⟩, ⟨24, true, (181927/1000000)⟩, ⟨28, true, (38953/250000)⟩, ⟨347, true, (969/2500)⟩, ⟨25, true, (157003/500000)⟩, ⟨27, true, (64003/500000)⟩, ⟨237, true, (324089/1000000)⟩, ⟨579, true, (52199/500000)⟩, ⟨156, false, (703013/1000000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (401/4000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134522933/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 40, 41, 46, 48, 50, 54, 55, 62, 69, 70, 71, 72, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [60, 80, 87, 37, 38, 19, 36], ⟨46, true, (236753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [61, 81, 88, 38, 43, 9, 23], ⟨67, true, (10621/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 3,1, false⟩, [62, 82, 89, 39, 6, 57], ⟨136, false, (72291/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [63, 83, 90, 40, 92, 88, 12], ⟨146, true, (234981/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [64, 84, 91, 41, 30, 44, 31], ⟨467, true, (219871/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [65, 85, 92, 42, 37, 18, 40], ⟨469, true, (248231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [66, 86, 93, 43, 94, 11, 8], ⟨567, true, (28209/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [67, 87, 94, 44, 38, 40, 77], ⟨167, true, (56223/500000)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (56223/500000)⟩, ⟨567, true, (28209/200000)⟩, ⟨469, true, (248231/1000000)⟩, ⟨467, true, (219871/1000000)⟩, ⟨146, true, (234981/500000)⟩, ⟨136, false, (72291/250000)⟩, ⟨67, true, (10621/62500)⟩, ⟨46, true, (236753/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [68, 88, 95, 45, 29, 19], ⟨678, true, (35091/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [24, 4, 90, 93, 94, 42], ⟨136, true, (24359/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [67, 82, 43, 15, 108, 51, 107], ⟨27, true, (64627/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [14, 2, 91, 92, 109, 0, 50], ⟨26, true, (56199/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [15, 3, 92, 93, 20, 30], ⟨36, true, (110319/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [16, 4, 93, 94, 56, 29], ⟨236, true, (15467/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [28, 84, 41, 88, 31, 18, 30], ⟨237, true, (344239/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [29, 85, 42, 89, 73, 98], ⟨347, false, (62889/100000)⟩⟩]
def state32 : List Endpoint := [⟨347, false, (62889/100000)⟩, ⟨237, true, (344239/1000000)⟩, ⟨236, true, (15467/125000)⟩, ⟨36, true, (110319/1000000)⟩, ⟨26, true, (56199/500000)⟩, ⟨27, true, (64627/500000)⟩, ⟨136, true, (24359/200000)⟩, ⟨678, true, (35091/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [30, 86, 43, 90, 101, 28], ⟨137, true, (30463/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,5, true⟩, [31, 87, 44, 91, 67, 64], ⟨457, false, (257311/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [63, 10, 11, 90, 59, 115, 6], ⟨27, true, (26183/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [72, 89, 21, 91, 115, 39, 37], ⟨37, true, (269291/1000000)⟩⟩, ⟨.polynomial 52, [1, 113, 108], ⟨25, true, (63383/200000)⟩⟩, ⟨.polynomial 53, [8, 20, 105], ⟨34, true, (55009/125000)⟩⟩, ⟨.polynomial 87, [2, 115, 27], ⟨35, true, (287037/500000)⟩⟩, ⟨.polynomial 87, [90, 3, 116], ⟨357, false, (128551/250000)⟩⟩]
def state33 : List Endpoint := [⟨357, false, (128551/250000)⟩, ⟨35, true, (287037/500000)⟩, ⟨34, true, (55009/125000)⟩, ⟨25, true, (63383/200000)⟩, ⟨37, true, (269291/1000000)⟩, ⟨27, true, (26183/200000)⟩, ⟨457, false, (257311/1000000)⟩, ⟨137, true, (30463/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 88, [11, 49, 104], ⟨38, true, (321971/1000000)⟩⟩, ⟨.polynomial 54, [119, 118, 25], ⟨45, true, (62541/200000)⟩⟩, ⟨.polynomial 55, [119, 48, 28], ⟨58, true, (21991/50000)⟩⟩, ⟨.polynomial 89, [13, 56, 111], ⟨234, true, (203673/500000)⟩⟩, ⟨.polynomial 0, [14, 115, 108], ⟨238, true, (38717/125000)⟩⟩, ⟨.polynomial 56, [113, 110, 24], ⟨347, true, (405871/1000000)⟩⟩, ⟨.polynomial 91, [114, 109, 24], ⟨349, true, (434231/1000000)⟩⟩, ⟨.polynomial 57, [21, 111, 54], ⟨138, true, (55197/125000)⟩⟩]
def state34 : List Endpoint := [⟨138, true, (55197/125000)⟩, ⟨349, true, (434231/1000000)⟩, ⟨347, true, (405871/1000000)⟩, ⟨238, true, (38717/125000)⟩, ⟨234, true, (203673/500000)⟩, ⟨58, true, (21991/50000)⟩, ⟨45, true, (62541/200000)⟩, ⟨38, true, (321971/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨138, true, (55197/125000)⟩, ⟨349, true, (434231/1000000)⟩, ⟨347, true, (405871/1000000)⟩, ⟨238, true, (38717/125000)⟩, ⟨234, true, (203673/500000)⟩, ⟨58, true, (21991/50000)⟩, ⟨45, true, (62541/200000)⟩, ⟨38, true, (321971/1000000)⟩, ⟨357, false, (128551/250000)⟩, ⟨35, true, (287037/500000)⟩, ⟨34, true, (55009/125000)⟩, ⟨25, true, (63383/200000)⟩, ⟨37, true, (269291/1000000)⟩, ⟨27, true, (26183/200000)⟩, ⟨457, false, (257311/1000000)⟩, ⟨137, true, (30463/200000)⟩, ⟨347, false, (62889/100000)⟩, ⟨237, true, (344239/1000000)⟩, ⟨678, true, (35091/250000)⟩, ⟨167, true, (56223/500000)⟩, ⟨567, true, (28209/200000)⟩, ⟨146, true, (234981/500000)⟩, ⟨136, false, (72291/250000)⟩, ⟨67, true, (10621/62500)⟩, ⟨46, true, (236753/1000000)⟩, ⟨457, true, (25341/200000)⟩, ⟨179, true, (1907/15625)⟩, ⟨578, true, (1657/10000)⟩, ⟨378, false, (474933/1000000)⟩, ⟨123, true, (405419/1000000)⟩, ⟨358, true, (147757/1000000)⟩, ⟨126, true, (294757/1000000)⟩, ⟨148, true, (10993/31250)⟩, ⟨389, true, (89979/250000)⟩, ⟨148, false, (693351/1000000)⟩, ⟨13, true, (13963/62500)⟩, ⟨278, true, (305851/1000000)⟩, ⟨168, true, (226781/1000000)⟩, ⟨568, true, (55707/500000)⟩, ⟨258, true, (266467/1000000)⟩, ⟨789, true, (12537/100000)⟩, ⟨149, true, (30999/250000)⟩, ⟨579, true, (52199/500000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (401/4000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 46, 52, 53, 55, 56, 60, 62, 66, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [15, 75, 26], ⟨139, true, (367363/1000000)⟩⟩, ⟨.polynomial 59, [79, 78, 19], ⟨378, true, (81591/250000)⟩⟩, ⟨.polynomial 62, [71, 29, 69], ⟨158, true, (3517/10000)⟩⟩, ⟨.polynomial 63, [22, 29, 69], ⟨169, true, (163747/500000)⟩⟩, ⟨.polynomial 64, [71, 30, 44], ⟨189, true, (170209/500000)⟩⟩, ⟨.polynomial 92, [99, 92, 16, 9, 63], ⟨24, true, (192891/1000000)⟩⟩, ⟨.polynomial 102, [100, 45, 17, 9, 64], ⟨28, true, (163271/1000000)⟩⟩, ⟨.polynomial 66, [101, 37, 16, 10, 70], ⟨235, true, (85219/250000)⟩⟩]
def state35 : List Endpoint := [⟨235, true, (85219/250000)⟩, ⟨28, true, (163271/1000000)⟩, ⟨24, true, (192891/1000000)⟩, ⟨189, true, (170209/500000)⟩, ⟨169, true, (163747/500000)⟩, ⟨158, true, (3517/10000)⟩, ⟨378, true, (81591/250000)⟩, ⟨139, true, (367363/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 93, [20, 85, 15, 86, 36], ⟨36, true, (115779/1000000)⟩⟩, ⟨.polynomial 94, [38, 42, 12, 8, 61], ⟨239, true, (18819/50000)⟩⟩, ⟨.polynomial 67, [27, 87, 13, 88, 38], ⟨236, true, (128059/1000000)⟩⟩, ⟨.polynomial 68, [93, 89, 92, 26, 27], ⟨136, true, (3911/31250)⟩⟩, ⟨.polynomial 6, [22, 44, 104, 92, 67], ⟨48, true, (206223/1000000)⟩⟩, ⟨.polynomial 69, [86, 54, 85, 45, 60], ⟨489, true, (144597/1000000)⟩⟩, ⟨.polynomial 70, [20, 82, 62, 86, 61], ⟨59, true, (25101/200000)⟩⟩, ⟨.polynomial 71, [88, 83, 87, 12, 62], ⟨589, true, (135153/1000000)⟩⟩]
def state36 : List Endpoint := [⟨589, true, (135153/1000000)⟩, ⟨59, true, (25101/200000)⟩, ⟨489, true, (144597/1000000)⟩, ⟨48, true, (206223/1000000)⟩, ⟨136, true, (3911/31250)⟩, ⟨236, true, (128059/1000000)⟩, ⟨239, true, (18819/50000)⟩, ⟨36, true, (115779/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 103, [51, 84, 104, 95, 67], ⟨15, true, (2047/20000)⟩⟩, ⟨.polynomial 11, [99, 85, 16, 91, 71], ⟨149, true, (125401/1000000)⟩⟩, ⟨.polynomial 12, [100, 85, 18, 89, 52], ⟨137, true, (38079/250000)⟩⟩, ⟨.polynomial 74, [100, 15, 95, 40, 41], ⟨469, true, (10259/40000)⟩⟩, ⟨.polynomial 15, [104, 18, 56, 97, 77], ⟨678, true, (28387/200000)⟩⟩, ⟨.polynomial 95, [25, 6, 22, 32, 11, 27, 85], ⟨249, true, (349613/1000000)⟩⟩, ⟨.polynomial 96, [51, 112, 3, 33, 39, 5, 86], ⟨127, true, (138287/1000000)⟩⟩, ⟨.polynomial 77, [21, 8, 56, 113, 98, 28, 87], ⟨789, true, (131587/1000000)⟩⟩]
def state37 : List Endpoint := [⟨789, true, (131587/1000000)⟩, ⟨127, true, (138287/1000000)⟩, ⟨249, true, (349613/1000000)⟩, ⟨678, true, (28387/200000)⟩, ⟨469, true, (10259/40000)⟩, ⟨137, true, (38079/250000)⟩, ⟨149, true, (125401/1000000)⟩, ⟨15, true, (2047/20000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 78, [92, 115, 6, 114, 96, 113, 71], ⟨79, true, (94641/1000000)⟩⟩, ⟨.polynomial 19, [107, 109, 57, 14, 105, 56, 77], ⟨246, true, (99277/500000)⟩⟩, ⟨.polynomial 98, [63, 27, 21, 107, 22, 106, 81], ⟨689, true, (183219/1000000)⟩⟩, ⟨.polynomial 79, [98, 104, 94, 108, 59, 105, 49], ⟨478, true, (172957/1000000)⟩⟩, ⟨.polynomial 80, [122, 53, 20, 119, 39, 30, 92], ⟨247, true, (196363/1000000)⟩⟩, ⟨.polynomial 25, [123, 67, 38, 113, 40, 106, 87], ⟨68, true, (30951/250000)⟩⟩, ⟨.polynomial 26, [113, 0, 36, 107, 39, 100, 95], ⟨568, true, (4659/40000)⟩⟩, ⟨.polynomial 27, [113, 115, 117, 108, 60, 101, 90], ⟨168, true, (115223/500000)⟩⟩]
def state38 : List Endpoint := [⟨168, true, (115223/500000)⟩, ⟨568, true, (4659/40000)⟩, ⟨68, true, (30951/250000)⟩, ⟨247, true, (196363/1000000)⟩, ⟨478, true, (172957/1000000)⟩, ⟨689, true, (183219/1000000)⟩, ⟨246, true, (99277/500000)⟩, ⟨79, true, (94641/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 28, [42, 99, 124, 30, 67, 4, 87], ⟨78, true, (24333/125000)⟩⟩, ⟨.polynomial 29, [37, 100, 119, 31, 62, 5, 88], ⟨278, true, (80699/250000)⟩⟩, ⟨.polynomial 99, [80, 127, 63], ⟨13, true, (249419/1000000)⟩⟩, ⟨.polynomial 100, [26, 59, 116], ⟨34, true, (111383/250000)⟩⟩, ⟨.polynomial 31, [27, 6, 113], ⟨38, true, (332583/1000000)⟩⟩, ⟨.polynomial 32, [127, 4, 64], ⟨58, true, (113341/250000)⟩⟩, ⟨.polynomial 33, [27, 12, 119], ⟨234, true, (419613/1000000)⟩⟩, ⟨.polynomial 83, [28, 123, 116], ⟨238, true, (314059/1000000)⟩⟩]
def state39 : List Endpoint := [⟨238, true, (314059/1000000)⟩, ⟨234, true, (419613/1000000)⟩, ⟨58, true, (113341/250000)⟩, ⟨38, true, (332583/1000000)⟩, ⟨34, true, (111383/250000)⟩, ⟨13, true, (249419/1000000)⟩, ⟨278, true, (80699/250000)⟩, ⟨78, true, (24333/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨238, true, (314059/1000000)⟩, ⟨234, true, (419613/1000000)⟩, ⟨58, true, (113341/250000)⟩, ⟨38, true, (332583/1000000)⟩, ⟨34, true, (111383/250000)⟩, ⟨13, true, (249419/1000000)⟩, ⟨278, true, (80699/250000)⟩, ⟨78, true, (24333/125000)⟩, ⟨168, true, (115223/500000)⟩, ⟨568, true, (4659/40000)⟩, ⟨68, true, (30951/250000)⟩, ⟨247, true, (196363/1000000)⟩, ⟨478, true, (172957/1000000)⟩, ⟨689, true, (183219/1000000)⟩, ⟨246, true, (99277/500000)⟩, ⟨79, true, (94641/1000000)⟩, ⟨789, true, (131587/1000000)⟩, ⟨127, true, (138287/1000000)⟩, ⟨249, true, (349613/1000000)⟩, ⟨678, true, (28387/200000)⟩, ⟨469, true, (10259/40000)⟩, ⟨137, true, (38079/250000)⟩, ⟨149, true, (125401/1000000)⟩, ⟨589, true, (135153/1000000)⟩, ⟨59, true, (25101/200000)⟩, ⟨489, true, (144597/1000000)⟩, ⟨48, true, (206223/1000000)⟩, ⟨136, true, (3911/31250)⟩, ⟨236, true, (128059/1000000)⟩, ⟨36, true, (115779/1000000)⟩, ⟨28, true, (163271/1000000)⟩, ⟨24, true, (192891/1000000)⟩, ⟨169, true, (163747/500000)⟩, ⟨138, true, (55197/125000)⟩, ⟨347, true, (405871/1000000)⟩, ⟨45, true, (62541/200000)⟩, ⟨357, false, (128551/250000)⟩, ⟨35, true, (287037/500000)⟩, ⟨25, true, (63383/200000)⟩, ⟨37, true, (269291/1000000)⟩, ⟨27, true, (26183/200000)⟩, ⟨457, false, (257311/1000000)⟩, ⟨347, false, (62889/100000)⟩, ⟨237, true, (344239/1000000)⟩, ⟨567, true, (28209/200000)⟩, ⟨67, true, (10621/62500)⟩, ⟨123, true, (405419/1000000)⟩, ⟨579, true, (52199/500000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 40, 42, 46, 48, 49, 51, 52, 53, 54, 56, 57, 60, 63, 69, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 34, [59, 34, 75], ⟨137, false, (47203/125000)⟩⟩, ⟨.polynomial 84, [60, 51, 34], ⟨148, false, (683919/1000000)⟩⟩, ⟨.polynomial 36, [87, 82, 22], ⟨349, true, (17699/40000)⟩⟩, ⟨.polynomial 37, [30, 84, 11], ⟨138, true, (224299/500000)⟩⟩, ⟨.polynomial 38, [86, 85, 23], ⟨378, true, (65587/200000)⟩⟩, ⟨.polynomial 39, [86, 85, 18], ⟨389, true, (369219/1000000)⟩⟩, ⟨.polynomial 40, [81, 18, 77], ⟨148, true, (358957/1000000)⟩⟩, ⟨.polynomial 101, [53, 60], ⟨126, true, (78741/250000)⟩⟩]
def state40 : List Endpoint := [⟨126, true, (78741/250000)⟩, ⟨148, true, (358957/1000000)⟩, ⟨389, true, (369219/1000000)⟩, ⟨378, true, (65587/200000)⟩, ⟨138, true, (224299/500000)⟩, ⟨349, true, (17699/40000)⟩, ⟨148, false, (683919/1000000)⟩, ⟨137, false, (47203/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 86, [3, 44], ⟨358, true, (1631/10000)⟩⟩, ⟨.polynomial 45, [43, 69], ⟨357, true, (110883/500000)⟩⟩, ⟨.polynomial 47, [11], ⟨123, true, (419613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [79, 1, 104, 50, 78, 68], ⟨378, false, (472243/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [79, 93, 22, 41, 78, 76], ⟨69, false, (723249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [80, 94, 23, 42, 48, 100, 90], ⟨456, true, (136081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [80, 93, 29, 53, 16, 5, 37], ⟨578, true, (86781/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [63, 59, 60, 108, 106, 87, 47], ⟨179, true, (24563/200000)⟩⟩]
def state41 : List Endpoint := [⟨179, true, (24563/200000)⟩, ⟨578, true, (86781/500000)⟩, ⟨456, true, (136081/1000000)⟩, ⟨69, false, (723249/1000000)⟩, ⟨378, false, (472243/1000000)⟩, ⟨123, true, (419613/1000000)⟩, ⟨357, true, (110883/500000)⟩, ⟨358, true, (1631/10000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 86, 31, 61, 51, 2, 92], ⟨457, true, (15861/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [78, 98, 105, 45, 48, 21, 43], ⟨46, true, (253731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [79, 99, 106, 46, 58, 57, 25], ⟨67, true, (22711/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 3,1, false⟩, [80, 100, 107, 47, 8, 75], ⟨136, false, (285977/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [81, 101, 108, 48, 110, 106, 13], ⟨146, true, (473919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [82, 102, 109, 49, 32, 55, 33], ⟨467, true, (115251/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [83, 103, 110, 50, 40, 19, 47], ⟨469, true, (257499/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [84, 104, 111, 51, 112, 13, 8], ⟨567, true, (146813/1000000)⟩⟩]
def state42 : List Endpoint := [⟨567, true, (146813/1000000)⟩, ⟨469, true, (257499/1000000)⟩, ⟨467, true, (115251/500000)⟩, ⟨146, true, (473919/1000000)⟩, ⟨136, false, (285977/1000000)⟩, ⟨67, true, (22711/125000)⟩, ⟨46, true, (253731/1000000)⟩, ⟨457, true, (15861/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [85, 105, 112, 52, 41, 45, 95], ⟨167, true, (116483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [86, 106, 113, 53, 31, 20], ⟨678, true, (36523/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [85, 5, 53, 111, 84, 78], ⟨156, false, (140407/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [86, 102, 48, 61, 111, 20], ⟨478, true, (176087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,4, false⟩, [70, 6, 110, 113, 97, 122], ⟨46, false, (288669/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [71, 7, 111, 114, 89, 70], ⟨456, false, (91211/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [88, 103, 51, 20, 127, 68, 126], ⟨27, true, (131911/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [19, 5, 112, 113, 128, 0, 61], ⟨26, true, (114501/1000000)⟩⟩]
def state43 : List Endpoint := [⟨26, true, (114501/1000000)⟩, ⟨27, true, (131911/1000000)⟩, ⟨456, false, (91211/250000)⟩, ⟨46, false, (288669/500000)⟩, ⟨478, true, (176087/1000000)⟩, ⟨156, false, (140407/200000)⟩, ⟨678, true, (36523/250000)⟩, ⟨167, true, (116483/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨26, true, (114501/1000000)⟩, ⟨456, false, (91211/250000)⟩, ⟨46, false, (288669/500000)⟩, ⟨478, true, (176087/1000000)⟩, ⟨156, false, (140407/200000)⟩, ⟨678, true, (36523/250000)⟩, ⟨167, true, (116483/1000000)⟩, ⟨567, true, (146813/1000000)⟩, ⟨469, true, (257499/1000000)⟩, ⟨467, true, (115251/500000)⟩, ⟨146, true, (473919/1000000)⟩, ⟨136, false, (285977/1000000)⟩, ⟨67, true, (22711/125000)⟩, ⟨46, true, (253731/1000000)⟩, ⟨457, true, (15861/125000)⟩, ⟨179, true, (24563/200000)⟩, ⟨578, true, (86781/500000)⟩, ⟨378, false, (472243/1000000)⟩, ⟨123, true, (419613/1000000)⟩, ⟨357, true, (110883/500000)⟩, ⟨358, true, (1631/10000)⟩, ⟨126, true, (78741/250000)⟩, ⟨389, true, (369219/1000000)⟩, ⟨138, true, (224299/500000)⟩, ⟨148, false, (683919/1000000)⟩, ⟨137, false, (47203/125000)⟩, ⟨238, true, (314059/1000000)⟩, ⟨234, true, (419613/1000000)⟩, ⟨38, true, (332583/1000000)⟩, ⟨13, true, (249419/1000000)⟩, ⟨278, true, (80699/250000)⟩, ⟨78, true, (24333/125000)⟩, ⟨168, true, (115223/500000)⟩, ⟨568, true, (4659/40000)⟩, ⟨68, true, (30951/250000)⟩, ⟨246, true, (99277/500000)⟩, ⟨789, true, (131587/1000000)⟩, ⟨149, true, (125401/1000000)⟩, ⟨59, true, (25101/200000)⟩, ⟨35, true, (287037/500000)⟩, ⟨25, true, (63383/200000)⟩, ⟨37, true, (269291/1000000)⟩, ⟨237, true, (344239/1000000)⟩, ⟨579, true, (52199/500000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42, 46, 48, 54, 56, 69, 70, 71, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [17, 5, 77, 78, 41, 28], ⟨36, true, (1852/15625)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [18, 6, 78, 79, 43, 27], ⟨236, true, (3241/25000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [26, 69, 5, 73, 29, 20, 28], ⟨237, true, (355589/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [27, 70, 6, 74, 58, 83], ⟨347, false, (25019/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [28, 71, 7, 75, 86, 27], ⟨137, true, (155371/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,5, true⟩, [29, 72, 8, 76, 53, 50], ⟨457, false, (256639/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [10, 12, 13, 75, 46, 97, 6], ⟨27, true, (133/1000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [57, 74, 23, 76, 46, 36, 35], ⟨37, true, (923/3125)⟩⟩]
def state44 : List Endpoint := [⟨37, true, (923/3125)⟩, ⟨27, true, (133/1000)⟩, ⟨457, false, (256639/1000000)⟩, ⟨137, true, (155371/1000000)⟩, ⟨347, false, (25019/40000)⟩, ⟨237, true, (355589/1000000)⟩, ⟨236, true, (3241/25000)⟩, ⟨36, true, (1852/15625)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 52, [1, 96, 92], ⟨25, true, (319/1000)⟩⟩, ⟨.polynomial 53, [8, 22, 90], ⟨34, true, (465259/1000000)⟩⟩, ⟨.polynomial 87, [2, 98, 29], ⟨35, true, (305063/500000)⟩⟩, ⟨.polynomial 87, [75, 3, 99], ⟨357, false, (97627/200000)⟩⟩, ⟨.polynomial 88, [11, 46, 89], ⟨38, true, (83833/250000)⟩⟩, ⟨.polynomial 54, [102, 101, 27], ⟨45, true, (39111/125000)⟩⟩, ⟨.polynomial 55, [102, 45, 30], ⟨58, true, (230613/500000)⟩⟩, ⟨.polynomial 89, [13, 50, 96], ⟨234, true, (210597/500000)⟩⟩]
def state45 : List Endpoint := [⟨234, true, (210597/500000)⟩, ⟨58, true, (230613/500000)⟩, ⟨45, true, (39111/125000)⟩, ⟨38, true, (83833/250000)⟩, ⟨357, false, (97627/200000)⟩, ⟨35, true, (305063/500000)⟩, ⟨34, true, (465259/1000000)⟩, ⟨25, true, (319/1000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 0, [14, 99, 93], ⟨238, true, (7891/25000)⟩⟩, ⟨.polynomial 56, [98, 95, 26], ⟨347, true, (208251/500000)⟩⟩, ⟨.polynomial 91, [99, 94, 26], ⟨349, true, (443499/1000000)⟩⟩, ⟨.polynomial 58, [14, 94, 34], ⟨139, true, (185593/500000)⟩⟩, ⟨.polynomial 59, [98, 97, 25], ⟨378, true, (83023/250000)⟩⟩, ⟨.polynomial 61, [92, 24, 88], ⟨148, true, (362087/1000000)⟩⟩, ⟨.polynomial 62, [91, 38, 89], ⟨158, true, (179781/500000)⟩⟩, ⟨.polynomial 63, [29, 38, 89], ⟨169, true, (166149/500000)⟩⟩]
def state46 : List Endpoint := [⟨169, true, (166149/500000)⟩, ⟨158, true, (179781/500000)⟩, ⟨148, true, (362087/1000000)⟩, ⟨378, true, (83023/250000)⟩, ⟨139, true, (185593/500000)⟩, ⟨349, true, (443499/1000000)⟩, ⟨347, true, (208251/500000)⟩, ⟨238, true, (7891/25000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 64, [91, 39, 60], ⟨189, true, (173701/500000)⟩⟩, ⟨.polynomial 104, [117, 11, 16, 15, 89], ⟨24, true, (202529/1000000)⟩⟩, ⟨.polynomial 65, [118, 11, 17, 13, 90], ⟨28, true, (85491/500000)⟩⟩, ⟨.polynomial 105, [16, 113, 56, 65, 89], ⟨15, true, (104899/1000000)⟩⟩, ⟨.polynomial 66, [120, 48, 17, 11, 91], ⟨235, true, (11553/31250)⟩⟩, ⟨.polynomial 93, [21, 106, 16, 107, 46], ⟨36, true, (124203/1000000)⟩⟩, ⟨.polynomial 94, [48, 52, 13, 10, 82], ⟨239, true, (394333/1000000)⟩⟩, ⟨.polynomial 67, [28, 108, 14, 109, 48], ⟨236, true, (66093/500000)⟩⟩]
def state47 : List Endpoint := [⟨236, true, (66093/500000)⟩, ⟨239, true, (394333/1000000)⟩, ⟨36, true, (124203/1000000)⟩, ⟨235, true, (11553/31250)⟩, ⟨15, true, (104899/1000000)⟩, ⟨28, true, (85491/500000)⟩, ⟨24, true, (202529/1000000)⟩, ⟨189, true, (173701/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 68, [114, 110, 113, 27, 28], ⟨136, true, (12629/100000)⟩⟩, ⟨.polynomial 6, [23, 11, 123, 113, 88], ⟨48, true, (44361/200000)⟩⟩, ⟨.polynomial 69, [107, 71, 106, 12, 82], ⟨489, true, (74079/500000)⟩⟩, ⟨.polynomial 70, [21, 103, 7, 107, 83], ⟨59, true, (63487/500000)⟩⟩, ⟨.polynomial 71, [109, 104, 108, 13, 84], ⟨589, true, (137543/1000000)⟩⟩, ⟨.polynomial 103, [66, 105, 123, 116, 88], ⟨15, true, (1654/15625)⟩⟩, ⟨.polynomial 11, [120, 106, 18, 112, 92], ⟨149, true, (6297/50000)⟩⟩, ⟨.polynomial 74, [120, 15, 115, 49, 50], ⟨469, true, (131091/500000)⟩⟩]
def state48 : List Endpoint := [⟨469, true, (131091/500000)⟩, ⟨149, true, (6297/50000)⟩, ⟨15, true, (1654/15625)⟩, ⟨589, true, (137543/1000000)⟩, ⟨59, true, (63487/500000)⟩, ⟨489, true, (74079/500000)⟩, ⟨48, true, (44361/200000)⟩, ⟨136, true, (12629/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨469, true, (131091/500000)⟩, ⟨149, true, (6297/50000)⟩, ⟨15, true, (1654/15625)⟩, ⟨589, true, (137543/1000000)⟩, ⟨59, true, (63487/500000)⟩, ⟨489, true, (74079/500000)⟩, ⟨48, true, (44361/200000)⟩, ⟨136, true, (12629/100000)⟩, ⟨236, true, (66093/500000)⟩, ⟨239, true, (394333/1000000)⟩, ⟨36, true, (124203/1000000)⟩, ⟨235, true, (11553/31250)⟩, ⟨28, true, (85491/500000)⟩, ⟨24, true, (202529/1000000)⟩, ⟨189, true, (173701/500000)⟩, ⟨169, true, (166149/500000)⟩, ⟨148, true, (362087/1000000)⟩, ⟨378, true, (83023/250000)⟩, ⟨139, true, (185593/500000)⟩, ⟨349, true, (443499/1000000)⟩, ⟨347, true, (208251/500000)⟩, ⟨234, true, (210597/500000)⟩, ⟨58, true, (230613/500000)⟩, ⟨45, true, (39111/125000)⟩, ⟨357, false, (97627/200000)⟩, ⟨35, true, (305063/500000)⟩, ⟨34, true, (465259/1000000)⟩, ⟨25, true, (319/1000)⟩, ⟨37, true, (923/3125)⟩, ⟨27, true, (133/1000)⟩, ⟨457, false, (256639/1000000)⟩, ⟨137, true, (155371/1000000)⟩, ⟨237, true, (355589/1000000)⟩, ⟨456, false, (91211/250000)⟩, ⟨46, false, (288669/500000)⟩, ⟨467, true, (115251/500000)⟩, ⟨67, true, (22711/125000)⟩, ⟨46, true, (253731/1000000)⟩, ⟨457, true, (15861/125000)⟩, ⟨578, true, (86781/500000)⟩, ⟨123, true, (419613/1000000)⟩, ⟨357, true, (110883/500000)⟩, ⟨126, true, (78741/250000)⟩, ⟨389, true, (369219/1000000)⟩, ⟨138, true, (224299/500000)⟩, ⟨137, false, (47203/125000)⟩, ⟨13, true, (249419/1000000)⟩, ⟨278, true, (80699/250000)⟩, ⟨168, true, (115223/500000)⟩, ⟨568, true, (4659/40000)⟩, ⟨579, true, (52199/500000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 41, 42, 49, 52, 53, 54, 56, 58, 59, 61, 62, 63, 65, 69, 70, 72, 73, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 106, [20, 73, 17, 76, 45], ⟨478, true, (184361/1000000)⟩⟩, ⟨.polynomial 15, [89, 18, 48, 83, 64], ⟨678, true, (73513/500000)⟩⟩, ⟨.polynomial 95, [23, 6, 21, 29, 11, 25, 72], ⟨249, true, (72639/200000)⟩⟩, ⟨.polynomial 96, [43, 96, 34, 30, 35, 5, 73], ⟨127, true, (28803/200000)⟩⟩, ⟨.polynomial 77, [21, 8, 47, 97, 84, 26, 74], ⟨789, true, (68111/500000)⟩⟩, ⟨.polynomial 78, [79, 99, 6, 98, 82, 97, 60], ⟨79, true, (18961/200000)⟩⟩, ⟨.polynomial 19, [93, 94, 22, 14, 91, 48, 64], ⟨246, true, (205357/1000000)⟩⟩, ⟨.polynomial 98, [55, 26, 21, 93, 22, 92, 68], ⟨689, true, (188723/1000000)⟩⟩]
def state49 : List Endpoint := [⟨689, true, (188723/1000000)⟩, ⟨246, true, (205357/1000000)⟩, ⟨79, true, (18961/200000)⟩, ⟨789, true, (68111/500000)⟩, ⟨127, true, (28803/200000)⟩, ⟨249, true, (72639/200000)⟩, ⟨678, true, (73513/500000)⟩, ⟨478, true, (184361/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 107, [87, 88, 82, 28, 85, 39, 32], ⟨149, true, (33121/250000)⟩⟩, ⟨.polynomial 80, [106, 47, 20, 103, 36, 29, 79], ⟨247, true, (8171/40000)⟩⟩, ⟨.polynomial 108, [56, 60, 28, 103, 101, 51, 78], ⟨157, true, (24181/250000)⟩⟩, ⟨.polynomial 25, [108, 60, 36, 99, 38, 93, 75], ⟨68, true, (6457/50000)⟩⟩, ⟨.polynomial 27, [99, 100, 102, 94, 52, 87, 77], ⟨168, true, (116223/500000)⟩⟩, ⟨.polynomial 28, [39, 86, 108, 30, 59, 12, 74], ⟨78, true, (103769/500000)⟩⟩, ⟨.polynomial 29, [35, 87, 104, 31, 54, 13, 75], ⟨278, true, (84007/250000)⟩⟩, ⟨.polynomial 99, [69, 111, 55], ⟨13, true, (263613/1000000)⟩⟩]
def state50 : List Endpoint := [⟨13, true, (263613/1000000)⟩, ⟨278, true, (84007/250000)⟩, ⟨78, true, (103769/500000)⟩, ⟨168, true, (116223/500000)⟩, ⟨68, true, (6457/50000)⟩, ⟨157, true, (24181/250000)⟩, ⟨247, true, (8171/40000)⟩, ⟨149, true, (33121/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 100, [26, 53, 102], ⟨34, true, (235467/500000)⟩⟩, ⟨.polynomial 31, [27, 5, 99], ⟨38, true, (346343/1000000)⟩⟩, ⟨.polynomial 32, [111, 4, 57], ⟨58, true, (4741/10000)⟩⟩, ⟨.polynomial 33, [27, 12, 105], ⟨234, true, (430543/1000000)⟩⟩, ⟨.polynomial 83, [28, 108, 102], ⟨238, true, (159093/500000)⟩⟩, ⟨.polynomial 34, [82, 41, 97], ⟨137, false, (366993/1000000)⟩⟩, ⟨.polynomial 84, [83, 75, 66], ⟨148, false, (676897/1000000)⟩⟩, ⟨.polynomial 36, [109, 104, 23], ⟨349, true, (224091/500000)⟩⟩]
def state51 : List Endpoint := [⟨349, true, (224091/500000)⟩, ⟨148, false, (676897/1000000)⟩, ⟨137, false, (366993/1000000)⟩, ⟨238, true, (159093/500000)⟩, ⟨234, true, (430543/1000000)⟩, ⟨58, true, (4741/10000)⟩, ⟨38, true, (346343/1000000)⟩, ⟨34, true, (235467/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 37, [31, 106, 11], ⟨138, true, (56467/125000)⟩⟩, ⟨.polynomial 38, [108, 107, 23], ⟨378, true, (166513/500000)⟩⟩, ⟨.polynomial 39, [108, 107, 18], ⟨389, true, (374723/1000000)⟩⟩, ⟨.polynomial 40, [103, 26, 100], ⟨148, true, (370361/1000000)⟩⟩, ⟨.polynomial 101, [68, 84], ⟨126, true, (40749/125000)⟩⟩, ⟨.polynomial 86, [3, 53], ⟨358, true, (174119/1000000)⟩⟩, ⟨.polynomial 45, [50, 92], ⟨357, true, (9103/40000)⟩⟩, ⟨.polynomial 109, [66, 64], ⟨567, true, (29659/200000)⟩⟩]
def state52 : List Endpoint := [⟨567, true, (29659/200000)⟩, ⟨357, true, (9103/40000)⟩, ⟨358, true, (174119/1000000)⟩, ⟨126, true, (40749/125000)⟩, ⟨148, true, (370361/1000000)⟩, ⟨389, true, (374723/1000000)⟩, ⟨378, true, (166513/500000)⟩, ⟨138, true, (56467/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 47, [12], ⟨123, true, (430543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [103, 2, 126, 61, 104, 95], ⟨347, false, (623807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [104, 3, 127, 62, 103, 93], ⟨378, false, (469331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,6, false⟩, [105, 4, 128, 63, 69, 121, 68], ⟨467, false, (434607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [104, 116, 30, 64, 17, 6, 39], ⟨578, true, (35793/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [88, 5, 73, 130, 128, 111, 52], ⟨179, true, (61713/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [104, 33, 32, 24, 61, 116, 115], ⟨457, true, (63587/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [102, 121, 127, 47, 52, 22, 45], ⟨46, true, (134469/500000)⟩⟩]
def state53 : List Endpoint := [⟨46, true, (134469/500000)⟩, ⟨457, true, (63587/500000)⟩, ⟨179, true, (61713/500000)⟩, ⟨578, true, (35793/200000)⟩, ⟨467, false, (434607/1000000)⟩, ⟨378, false, (469331/1000000)⟩, ⟨347, false, (623807/1000000)⟩, ⟨123, true, (430543/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨46, true, (134469/500000)⟩, ⟨457, true, (63587/500000)⟩, ⟨179, true, (61713/500000)⟩, ⟨578, true, (35793/200000)⟩, ⟨467, false, (434607/1000000)⟩, ⟨378, false, (469331/1000000)⟩, ⟨347, false, (623807/1000000)⟩, ⟨123, true, (430543/1000000)⟩, ⟨357, true, (9103/40000)⟩, ⟨358, true, (174119/1000000)⟩, ⟨126, true, (40749/125000)⟩, ⟨148, true, (370361/1000000)⟩, ⟨389, true, (374723/1000000)⟩, ⟨378, true, (166513/500000)⟩, ⟨138, true, (56467/125000)⟩, ⟨349, true, (224091/500000)⟩, ⟨148, false, (676897/1000000)⟩, ⟨137, false, (366993/1000000)⟩, ⟨238, true, (159093/500000)⟩, ⟨234, true, (430543/1000000)⟩, ⟨38, true, (346343/1000000)⟩, ⟨13, true, (263613/1000000)⟩, ⟨278, true, (84007/250000)⟩, ⟨78, true, (103769/500000)⟩, ⟨168, true, (116223/500000)⟩, ⟨68, true, (6457/50000)⟩, ⟨157, true, (24181/250000)⟩, ⟨247, true, (8171/40000)⟩, ⟨149, true, (33121/250000)⟩, ⟨246, true, (205357/1000000)⟩, ⟨79, true, (18961/200000)⟩, ⟨789, true, (68111/500000)⟩, ⟨127, true, (28803/200000)⟩, ⟨249, true, (72639/200000)⟩, ⟨478, true, (184361/1000000)⟩, ⟨59, true, (63487/500000)⟩, ⟨489, true, (74079/500000)⟩, ⟨136, true, (12629/100000)⟩, ⟨236, true, (66093/500000)⟩, ⟨28, true, (85491/500000)⟩, ⟨347, true, (208251/500000)⟩, ⟨35, true, (305063/500000)⟩, ⟨25, true, (319/1000)⟩, ⟨37, true, (923/3125)⟩, ⟨27, true, (133/1000)⟩, ⟨457, false, (256639/1000000)⟩, ⟨137, true, (155371/1000000)⟩, ⟨237, true, (355589/1000000)⟩, ⟨579, true, (52199/500000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 39, 44, 45, 47, 48, 52, 60, 65, 67, 68, 69, 70, 71, 72, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [61, 80, 86, 38, 44, 43, 23], ⟨67, true, (38647/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 3,1, false⟩, [62, 81, 87, 39, 8, 57], ⟨136, false, (283523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [63, 82, 88, 40, 90, 87, 13], ⟨146, true, (240101/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [64, 83, 89, 41, 30, 43, 37], ⟨467, true, (60237/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [65, 84, 90, 42, 37, 19, 40], ⟨469, true, (16487/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [66, 85, 91, 43, 92, 13, 8], ⟨567, true, (37661/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [67, 86, 92, 44, 38, 52, 77], ⟨167, true, (23691/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [68, 87, 93, 45, 29, 20], ⟨678, true, (75103/500000)⟩⟩]
def state54 : List Endpoint := [⟨678, true, (75103/500000)⟩, ⟨167, true, (23691/200000)⟩, ⟨567, true, (37661/250000)⟩, ⟨469, true, (16487/62500)⟩, ⟨467, true, (60237/250000)⟩, ⟨146, true, (240101/500000)⟩, ⟨136, false, (283523/1000000)⟩, ⟨67, true, (38647/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [67, 5, 45, 92, 66, 61], ⟨156, false, (140259/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [68, 83, 55, 49, 92, 20], ⟨478, true, (185859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,4, false⟩, [16, 6, 91, 94, 79, 102], ⟨46, false, (575203/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 7, 92, 95, 96, 57], ⟨136, true, (31657/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [18, 8, 93, 96, 72, 57], ⟨456, false, (11373/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [71, 39, 59, 21, 108, 55, 107], ⟨27, true, (133061/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [19, 6, 94, 95, 109, 0, 53], ⟨26, true, (11639/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [20, 7, 95, 96, 58, 35], ⟨36, true, (31789/250000)⟩⟩]
def state55 : List Endpoint := [⟨36, true, (31789/250000)⟩, ⟨26, true, (11639/100000)⟩, ⟨27, true, (133061/1000000)⟩, ⟨456, false, (11373/31250)⟩, ⟨136, true, (31657/250000)⟩, ⟨46, false, (575203/1000000)⟩, ⟨478, true, (185859/1000000)⟩, ⟨156, false, (140259/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [21, 8, 96, 97, 63, 34], ⟨236, true, (133511/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [33, 88, 7, 91, 36, 24, 35], ⟨237, true, (364473/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [34, 89, 8, 92, 103, 32], ⟨137, true, (78707/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,5, true⟩, [35, 90, 9, 93, 72, 69], ⟨457, false, (256127/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [11, 13, 14, 46, 62, 114, 5], ⟨27, true, (134399/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [76, 92, 24, 47, 62, 42, 41], ⟨37, true, (312341/1000000)⟩⟩, ⟨.polynomial 52, [1, 113, 109], ⟨25, true, (320399/1000000)⟩⟩, ⟨.polynomial 53, [7, 23, 107], ⟨34, true, (244547/500000)⟩⟩]
def state56 : List Endpoint := [⟨34, true, (244547/500000)⟩, ⟨25, true, (320399/1000000)⟩, ⟨37, true, (312341/1000000)⟩, ⟨27, true, (134399/1000000)⟩, ⟨457, false, (256127/1000000)⟩, ⟨137, true, (78707/500000)⟩, ⟨237, true, (364473/1000000)⟩, ⟨236, true, (133511/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 87, [2, 115, 32], ⟨35, true, (158229/250000)⟩⟩, ⟨.polynomial 87, [93, 3, 116], ⟨357, false, (235577/500000)⟩⟩, ⟨.polynomial 88, [10, 51, 106], ⟨38, true, (21831/62500)⟩⟩, ⟨.polynomial 110, [5, 57, 105], ⟨39, true, (250073/500000)⟩⟩, ⟨.polynomial 54, [120, 119, 29], ⟨45, true, (156587/500000)⟩⟩, ⟨.polynomial 111, [120, 28, 23], ⟨56, true, (436879/1000000)⟩⟩, ⟨.polynomial 55, [121, 53, 33], ⟨58, true, (479503/1000000)⟩⟩, ⟨.polynomial 89, [14, 60, 115], ⟨234, true, (107967/250000)⟩⟩]
def state57 : List Endpoint := [⟨234, true, (107967/250000)⟩, ⟨58, true, (479503/1000000)⟩, ⟨56, true, (436879/1000000)⟩, ⟨45, true, (156587/500000)⟩, ⟨39, true, (250073/500000)⟩, ⟨38, true, (21831/62500)⟩, ⟨357, false, (235577/500000)⟩, ⟨35, true, (158229/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨234, true, (107967/250000)⟩, ⟨58, true, (479503/1000000)⟩, ⟨56, true, (436879/1000000)⟩, ⟨45, true, (156587/500000)⟩, ⟨39, true, (250073/500000)⟩, ⟨38, true, (21831/62500)⟩, ⟨357, false, (235577/500000)⟩, ⟨35, true, (158229/250000)⟩, ⟨34, true, (244547/500000)⟩, ⟨25, true, (320399/1000000)⟩, ⟨37, true, (312341/1000000)⟩, ⟨27, true, (134399/1000000)⟩, ⟨457, false, (256127/1000000)⟩, ⟨137, true, (78707/500000)⟩, ⟨237, true, (364473/1000000)⟩, ⟨236, true, (133511/1000000)⟩, ⟨456, false, (11373/31250)⟩, ⟨136, true, (31657/250000)⟩, ⟨46, false, (575203/1000000)⟩, ⟨478, true, (185859/1000000)⟩, ⟨678, true, (75103/500000)⟩, ⟨167, true, (23691/200000)⟩, ⟨469, true, (16487/62500)⟩, ⟨467, true, (60237/250000)⟩, ⟨146, true, (240101/500000)⟩, ⟨136, false, (283523/1000000)⟩, ⟨67, true, (38647/200000)⟩, ⟨46, true, (134469/500000)⟩, ⟨457, true, (63587/500000)⟩, ⟨179, true, (61713/500000)⟩, ⟨578, true, (35793/200000)⟩, ⟨467, false, (434607/1000000)⟩, ⟨378, false, (469331/1000000)⟩, ⟨123, true, (430543/1000000)⟩, ⟨357, true, (9103/40000)⟩, ⟨358, true, (174119/1000000)⟩, ⟨126, true, (40749/125000)⟩, ⟨389, true, (374723/1000000)⟩, ⟨148, false, (676897/1000000)⟩, ⟨137, false, (366993/1000000)⟩, ⟨13, true, (263613/1000000)⟩, ⟨278, true, (84007/250000)⟩, ⟨168, true, (116223/500000)⟩, ⟨68, true, (6457/50000)⟩, ⟨157, true, (24181/250000)⟩, ⟨149, true, (33121/250000)⟩, ⟨789, true, (68111/500000)⟩, ⟨59, true, (63487/500000)⟩, ⟨579, true, (52199/500000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 48, 49, 53, 54, 56, 57, 58, 60, 63, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 0, [15, 84, 79], ⟨238, true, (319511/1000000)⟩⟩, ⟨.polynomial 112, [84, 18, 25], ⟨134, true, (69983/100000)⟩⟩, ⟨.polynomial 56, [85, 82, 25], ⟨347, true, (106737/250000)⟩⟩, ⟨.polynomial 91, [86, 81, 25], ⟨349, true, (7028/15625)⟩⟩, ⟨.polynomial 57, [21, 83, 46], ⟨138, true, (226037/500000)⟩⟩, ⟨.polynomial 58, [18, 82, 34], ⟨139, true, (4673/12500)⟩⟩, ⟨.polynomial 59, [86, 85, 26], ⟨378, true, (168103/500000)⟩⟩, ⟨.polynomial 61, [80, 26, 77], ⟨148, true, (371859/1000000)⟩⟩]
def state58 : List Endpoint := [⟨148, true, (371859/1000000)⟩, ⟨378, true, (168103/500000)⟩, ⟨139, true, (4673/12500)⟩, ⟨138, true, (226037/500000)⟩, ⟨349, true, (7028/15625)⟩, ⟨347, true, (106737/250000)⟩, ⟨134, true, (69983/100000)⟩, ⟨238, true, (319511/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 62, [52, 38, 78], ⟨158, true, (368689/1000000)⟩⟩, ⟨.polynomial 63, [30, 38, 78], ⟨169, true, (334881/1000000)⟩⟩, ⟨.polynomial 64, [80, 39, 56], ⟨189, true, (44081/125000)⟩⟩, ⟨.polynomial 104, [104, 14, 20, 19, 78], ⟨24, true, (42403/200000)⟩⟩, ⟨.polynomial 65, [105, 13, 21, 17, 79], ⟨28, true, (178561/1000000)⟩⟩, ⟨.polynomial 105, [20, 100, 53, 60, 78], ⟨15, true, (13751/125000)⟩⟩, ⟨.polynomial 113, [24, 61, 18, 103, 81], ⟨79, true, (19663/200000)⟩⟩, ⟨.polynomial 66, [108, 50, 22, 14, 81], ⟨235, true, (388681/1000000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (388681/1000000)⟩, ⟨79, true, (19663/200000)⟩, ⟨15, true, (13751/125000)⟩, ⟨28, true, (178561/1000000)⟩, ⟨24, true, (42403/200000)⟩, ⟨189, true, (44081/125000)⟩, ⟨169, true, (334881/1000000)⟩, ⟨158, true, (368689/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 93, [26, 95, 21, 96, 48], ⟨36, true, (65553/500000)⟩⟩, ⟨.polynomial 94, [50, 54, 16, 11, 73], ⟨239, true, (25433/62500)⟩⟩, ⟨.polynomial 67, [32, 97, 17, 98, 50], ⟨236, true, (67767/500000)⟩⟩, ⟨.polynomial 6, [27, 11, 110, 101, 77], ⟨48, true, (14819/62500)⟩⟩, ⟨.polynomial 69, [95, 65, 94, 12, 73], ⟨489, true, (479/3125)⟩⟩, ⟨.polynomial 114, [28, 96, 24, 56, 85], ⟨345, true, (16171/125000)⟩⟩, ⟨.polynomial 70, [25, 93, 8, 96, 75], ⟨59, true, (64307/500000)⟩⟩, ⟨.polynomial 8, [1, 94, 104, 97, 76], ⟨359, true, (6319/31250)⟩⟩]
def state60 : List Endpoint := [⟨359, true, (6319/31250)⟩, ⟨59, true, (64307/500000)⟩, ⟨345, true, (16171/125000)⟩, ⟨489, true, (479/3125)⟩, ⟨48, true, (14819/62500)⟩, ⟨236, true, (67767/500000)⟩, ⟨239, true, (25433/62500)⟩, ⟨36, true, (65553/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 71, [99, 95, 98, 15, 77], ⟨589, true, (140317/1000000)⟩⟩, ⟨.polynomial 12, [23, 95, 20, 98, 63], ⟨137, true, (158261/1000000)⟩⟩, ⟨.polynomial 115, [109, 47, 106, 50, 57], ⟨136, true, (16013/125000)⟩⟩, ⟨.polynomial 74, [110, 17, 105, 51, 52], ⟨469, true, (1671/6250)⟩⟩, ⟨.polynomial 106, [25, 98, 21, 101, 67], ⟨478, true, (193391/1000000)⟩⟩, ⟨.polynomial 15, [113, 22, 70, 108, 89], ⟨678, true, (3773/25000)⟩⟩, ⟨.polynomial 95, [30, 7, 26, 39, 12, 33, 97], ⟨249, true, (373187/1000000)⟩⟩, ⟨.polynomial 96, [64, 120, 5, 40, 45, 17, 98], ⟨127, true, (74639/500000)⟩⟩]
def state61 : List Endpoint := [⟨127, true, (74639/500000)⟩, ⟨249, true, (373187/1000000)⟩, ⟨678, true, (3773/25000)⟩, ⟨478, true, (193391/1000000)⟩, ⟨469, true, (1671/6250)⟩, ⟨136, true, (16013/125000)⟩, ⟨137, true, (158261/1000000)⟩, ⟨589, true, (140317/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 77, [25, 9, 69, 121, 109, 33, 99], ⟨789, true, (139971/1000000)⟩⟩, ⟨.polynomial 19, [31, 117, 25, 14, 115, 69, 89], ⟨246, true, (42261/200000)⟩⟩, ⟨.polynomial 116, [36, 116, 77, 12, 35, 117, 102], ⟨568, true, (60721/500000)⟩⟩, ⟨.polynomial 98, [77, 31, 24, 118, 25, 117, 93], ⟨689, true, (96117/500000)⟩⟩, ⟨.polynomial 107, [112, 113, 107, 33, 110, 10, 42], ⟨149, true, (139891/1000000)⟩⟩, ⟨.polynomial 80, [130, 65, 21, 127, 46, 34, 104], ⟨247, true, (210803/1000000)⟩⟩, ⟨.polynomial 108, [78, 86, 32, 127, 125, 72, 103], ⟨157, true, (99427/1000000)⟩⟩, ⟨.polynomial 25, [132, 4, 46, 123, 48, 118, 100], ⟨68, true, (132741/1000000)⟩⟩]
def state62 : List Endpoint := [⟨68, true, (132741/1000000)⟩, ⟨157, true, (99427/1000000)⟩, ⟨247, true, (210803/1000000)⟩, ⟨149, true, (139891/1000000)⟩, ⟨689, true, (96117/500000)⟩, ⟨568, true, (60721/500000)⟩, ⟨246, true, (42261/200000)⟩, ⟨789, true, (139971/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨68, true, (132741/1000000)⟩, ⟨157, true, (99427/1000000)⟩, ⟨247, true, (210803/1000000)⟩, ⟨149, true, (139891/1000000)⟩, ⟨689, true, (96117/500000)⟩, ⟨246, true, (42261/200000)⟩, ⟨789, true, (139971/1000000)⟩, ⟨127, true, (74639/500000)⟩, ⟨249, true, (373187/1000000)⟩, ⟨678, true, (3773/25000)⟩, ⟨478, true, (193391/1000000)⟩, ⟨469, true, (1671/6250)⟩, ⟨136, true, (16013/125000)⟩, ⟨137, true, (158261/1000000)⟩, ⟨589, true, (140317/1000000)⟩, ⟨359, true, (6319/31250)⟩, ⟨59, true, (64307/500000)⟩, ⟨345, true, (16171/125000)⟩, ⟨489, true, (479/3125)⟩, ⟨48, true, (14819/62500)⟩, ⟨236, true, (67767/500000)⟩, ⟨36, true, (65553/500000)⟩, ⟨79, true, (19663/200000)⟩, ⟨28, true, (178561/1000000)⟩, ⟨24, true, (42403/200000)⟩, ⟨189, true, (44081/125000)⟩, ⟨169, true, (334881/1000000)⟩, ⟨378, true, (168103/500000)⟩, ⟨138, true, (226037/500000)⟩, ⟨347, true, (106737/250000)⟩, ⟨134, true, (69983/100000)⟩, ⟨234, true, (107967/250000)⟩, ⟨45, true, (156587/500000)⟩, ⟨357, false, (235577/500000)⟩, ⟨35, true, (158229/250000)⟩, ⟨34, true, (244547/500000)⟩, ⟨25, true, (320399/1000000)⟩, ⟨37, true, (312341/1000000)⟩, ⟨27, true, (134399/1000000)⟩, ⟨457, false, (256127/1000000)⟩, ⟨237, true, (364473/1000000)⟩, ⟨456, false, (11373/31250)⟩, ⟨46, false, (575203/1000000)⟩, ⟨467, true, (60237/250000)⟩, ⟨146, true, (240101/500000)⟩, ⟨67, true, (38647/200000)⟩, ⟨46, true, (134469/500000)⟩, ⟨578, true, (35793/200000)⟩, ⟨123, true, (430543/1000000)⟩, ⟨389, true, (374723/1000000)⟩, ⟨13, true, (263613/1000000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 28, 29, 30, 33, 35, 37, 38, 40, 43, 46, 47, 48, 49, 50, 51, 52, 54, 56, 58, 63, 64, 66, 67, 70, 73, 77, 80, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 27, [30, 85, 87, 80, 48, 73, 63], ⟨168, true, (29351/125000)⟩⟩, ⟨.polynomial 28, [36, 72, 93, 28, 51, 11, 60], ⟨78, true, (108539/500000)⟩⟩, ⟨.polynomial 29, [33, 73, 89, 29, 50, 12, 61], ⟨278, true, (346411/1000000)⟩⟩, ⟨.polynomial 30, [34, 28, 90, 52, 51, 21, 62], ⟨289, true, (119549/250000)⟩⟩, ⟨.polynomial 99, [58, 97, 52], ⟨13, true, (274543/1000000)⟩⟩, ⟨.polynomial 100, [26, 51, 89], ⟨34, true, (123261/250000)⟩⟩, ⟨.polynomial 31, [27, 6, 86], ⟨38, true, (356847/1000000)⟩⟩, ⟨.polynomial 117, [44, 29, 85], ⟨39, true, (62957/125000)⟩⟩]
def state63 : List Endpoint := [⟨39, true, (62957/125000)⟩, ⟨38, true, (356847/1000000)⟩, ⟨34, true, (123261/250000)⟩, ⟨13, true, (274543/1000000)⟩, ⟨289, true, (119549/250000)⟩, ⟨278, true, (346411/1000000)⟩, ⟨78, true, (108539/500000)⟩, ⟨168, true, (29351/125000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 32, [98, 6, 55], ⟨58, true, (489043/1000000)⟩⟩, ⟨.polynomial 33, [29, 14, 93], ⟨234, true, (439839/1000000)⟩⟩, ⟨.polynomial 83, [30, 95, 90], ⟨238, true, (160767/500000)⟩⟩, ⟨.polynomial 118, [95, 23, 55], ⟨134, true, (350653/500000)⟩⟩, ⟨.polynomial 34, [71, 41, 86], ⟨137, false, (356547/1000000)⟩⟩, ⟨.polynomial 84, [72, 66, 41], ⟨148, false, (673421/1000000)⟩⟩, ⟨.polynomial 36, [98, 93, 25], ⟨349, true, (5667/12500)⟩⟩, ⟨.polynomial 37, [27, 95, 14], ⟨138, true, (56989/125000)⟩⟩]
def state64 : List Endpoint := [⟨138, true, (56989/125000)⟩, ⟨349, true, (5667/12500)⟩, ⟨148, false, (673421/1000000)⟩, ⟨137, false, (356547/1000000)⟩, ⟨134, true, (350653/500000)⟩, ⟨238, true, (160767/500000)⟩, ⟨234, true, (439839/1000000)⟩, ⟨58, true, (489043/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 38, [97, 96, 25], ⟨378, true, (8423/25000)⟩⟩, ⟨.polynomial 39, [97, 96, 21], ⟨389, true, (189117/500000)⟩⟩, ⟨.polynomial 40, [92, 28, 89], ⟨148, true, (379391/1000000)⟩⟩, ⟨.polynomial 101, [67, 74], ⟨126, true, (334483/1000000)⟩⟩, ⟨.polynomial 86, [3, 53], ⟨358, true, (181747/1000000)⟩⟩, ⟨.polynomial 45, [50, 81], ⟨357, true, (233283/1000000)⟩⟩, ⟨.polynomial 109, [65, 63], ⟨567, true, (155229/1000000)⟩⟩, ⟨.polynomial 47, [13], ⟨123, true, (439839/1000000)⟩⟩]
def state65 : List Endpoint := [⟨123, true, (439839/1000000)⟩, ⟨567, true, (155229/1000000)⟩, ⟨357, true, (233283/1000000)⟩, ⟨358, true, (181747/1000000)⟩, ⟨126, true, (334483/1000000)⟩, ⟨148, true, (379391/1000000)⟩, ⟨389, true, (189117/500000)⟩, ⟨378, true, (8423/25000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 48, [12], ⟨145, false, (149347/500000)⟩⟩, ⟨.polynomial 119, [42], ⟨135, false, (108829/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [94, 4, 116, 63, 18, 42], ⟨79, true, (12409/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [95, 5, 117, 64, 96, 87], ⟨347, false, (77067/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [96, 6, 118, 65, 95, 86], ⟨378, false, (93487/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,6, false⟩, [97, 7, 119, 66, 71, 113, 70], ⟨467, false, (429019/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [96, 108, 3, 67, 21, 9, 44], ⟨578, true, (11491/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [82, 8, 76, 121, 119, 103, 57], ⟨179, true, (61877/500000)⟩⟩]
def state66 : List Endpoint := [⟨179, true, (61877/500000)⟩, ⟨578, true, (11491/62500)⟩, ⟨467, false, (429019/1000000)⟩, ⟨378, false, (93487/200000)⟩, ⟨347, false, (77067/125000)⟩, ⟨79, true, (12409/125000)⟩, ⟨135, false, (108829/125000)⟩, ⟨145, false, (149347/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [96, 38, 5, 30, 64, 108, 107], ⟨457, true, (801/6250)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [94, 113, 118, 53, 57, 27, 52], ⟨46, true, (70829/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [95, 114, 119, 54, 72, 71, 32], ⟨67, true, (201399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 3,1, false⟩, [96, 115, 120, 55, 11, 92], ⟨136, false, (70359/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [97, 116, 121, 56, 123, 24, 17], ⟨146, true, (243409/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [98, 117, 122, 57, 39, 66, 47], ⟨467, true, (124867/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [99, 118, 123, 58, 46, 23, 56], ⟨469, true, (270019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [100, 119, 124, 59, 46, 52, 110], ⟨167, true, (60143/500000)⟩⟩]
def state67 : List Endpoint := [⟨167, true, (60143/500000)⟩, ⟨469, true, (270019/1000000)⟩, ⟨467, true, (124867/500000)⟩, ⟨146, true, (243409/500000)⟩, ⟨136, false, (70359/250000)⟩, ⟨67, true, (201399/1000000)⟩, ⟨46, true, (70829/250000)⟩, ⟨457, true, (801/6250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨167, true, (60143/500000)⟩, ⟨469, true, (270019/1000000)⟩, ⟨467, true, (124867/500000)⟩, ⟨146, true, (243409/500000)⟩, ⟨136, false, (70359/250000)⟩, ⟨67, true, (201399/1000000)⟩, ⟨46, true, (70829/250000)⟩, ⟨457, true, (801/6250)⟩, ⟨179, true, (61877/500000)⟩, ⟨578, true, (11491/62500)⟩, ⟨467, false, (429019/1000000)⟩, ⟨378, false, (93487/200000)⟩, ⟨347, false, (77067/125000)⟩, ⟨79, true, (12409/125000)⟩, ⟨135, false, (108829/125000)⟩, ⟨145, false, (149347/500000)⟩, ⟨123, true, (439839/1000000)⟩, ⟨567, true, (155229/1000000)⟩, ⟨357, true, (233283/1000000)⟩, ⟨358, true, (181747/1000000)⟩, ⟨126, true, (334483/1000000)⟩, ⟨148, true, (379391/1000000)⟩, ⟨389, true, (189117/500000)⟩, ⟨378, true, (8423/25000)⟩, ⟨138, true, (56989/125000)⟩, ⟨148, false, (673421/1000000)⟩, ⟨137, false, (356547/1000000)⟩, ⟨134, true, (350653/500000)⟩, ⟨238, true, (160767/500000)⟩, ⟨234, true, (439839/1000000)⟩, ⟨38, true, (356847/1000000)⟩, ⟨13, true, (274543/1000000)⟩, ⟨289, true, (119549/250000)⟩, ⟨278, true, (346411/1000000)⟩, ⟨78, true, (108539/500000)⟩, ⟨168, true, (29351/125000)⟩, ⟨68, true, (132741/1000000)⟩, ⟨157, true, (99427/1000000)⟩, ⟨149, true, (139891/1000000)⟩, ⟨246, true, (42261/200000)⟩, ⟨789, true, (139971/1000000)⟩, ⟨136, true, (16013/125000)⟩, ⟨137, true, (158261/1000000)⟩, ⟨359, true, (6319/31250)⟩, ⟨59, true, (64307/500000)⟩, ⟨236, true, (67767/500000)⟩, ⟨28, true, (178561/1000000)⟩, ⟨347, true, (106737/250000)⟩, ⟨35, true, (158229/250000)⟩, ⟨25, true, (320399/1000000)⟩, ⟨37, true, (312341/1000000)⟩, ⟨27, true, (134399/1000000)⟩, ⟨457, false, (256127/1000000)⟩, ⟨237, true, (364473/1000000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 33, 35, 36, 37, 38, 39, 40, 41, 43, 45, 46, 52, 53, 55, 56, 60, 63, 69, 74, 76, 77, 78, 79, 80, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [64, 83, 88, 45, 33, 23], ⟨678, true, (153411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [65, 84, 89, 46, 33, 23], ⟨689, true, (192273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [64, 5, 43, 89, 16, 17], ⟨156, false, (694663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [65, 80, 45, 50, 89, 24], ⟨478, true, (12167/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 81, 46, 51, 47, 82, 79], ⟨579, true, (104587/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,4, false⟩, [17, 7, 89, 92, 77, 99], ⟨46, false, (71511/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [18, 8, 90, 93, 33, 48], ⟨136, true, (129659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [19, 9, 91, 94, 70, 59], ⟨456, false, (181339/500000)⟩⟩]
def state68 : List Endpoint := [⟨456, false, (181339/500000)⟩, ⟨136, true, (129659/1000000)⟩, ⟨46, false, (71511/125000)⟩, ⟨579, true, (104587/1000000)⟩, ⟨478, true, (12167/62500)⟩, ⟨156, false, (694663/1000000)⟩, ⟨689, true, (192273/1000000)⟩, ⟨678, true, (153411/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [19, 7, 91, 92, 105, 59, 54], ⟨26, true, (118259/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [20, 8, 92, 93, 59, 39], ⟨36, true, (6657/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [21, 9, 93, 94, 63, 38], ⟨236, true, (68243/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [36, 85, 7, 88, 40, 27, 39], ⟨237, true, (372071/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [37, 86, 8, 89, 39, 36], ⟨137, true, (39953/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,5, true⟩, [38, 87, 9, 90, 28, 68], ⟨457, false, (125291/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [11, 14, 31, 51, 63, 110, 5], ⟨27, true, (135991/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [74, 89, 24, 52, 63, 46, 45], ⟨37, true, (162413/500000)⟩⟩]
def state69 : List Endpoint := [⟨37, true, (162413/500000)⟩, ⟨27, true, (135991/1000000)⟩, ⟨457, false, (125291/500000)⟩, ⟨137, true, (39953/250000)⟩, ⟨237, true, (372071/1000000)⟩, ⟨236, true, (68243/500000)⟩, ⟨36, true, (6657/50000)⟩, ⟨26, true, (118259/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 52, [1, 109, 105], ⟨25, true, (321991/1000000)⟩⟩, ⟨.polynomial 53, [7, 23, 104], ⟨34, true, (31841/62500)⟩⟩, ⟨.polynomial 87, [2, 111, 36], ⟨35, true, (651109/1000000)⟩⟩, ⟨.polynomial 87, [90, 3, 112], ⟨357, false, (458669/1000000)⟩⟩, ⟨.polynomial 88, [10, 56, 103], ⟨38, true, (358881/1000000)⟩⟩, ⟨.polynomial 110, [5, 34, 102], ⟨39, true, (258549/500000)⟩⟩, ⟨.polynomial 54, [116, 115, 29], ⟨45, true, (3927/12500)⟩⟩, ⟨.polynomial 111, [116, 28, 40], ⟨56, true, (112407/250000)⟩⟩]
def state70 : List Endpoint := [⟨56, true, (112407/250000)⟩, ⟨45, true, (3927/12500)⟩, ⟨39, true, (258549/500000)⟩, ⟨38, true, (358881/1000000)⟩, ⟨357, false, (458669/1000000)⟩, ⟨35, true, (651109/1000000)⟩, ⟨34, true, (31841/62500)⟩, ⟨25, true, (321991/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 55, [117, 58, 33], ⟨58, true, (246967/500000)⟩⟩, ⟨.polynomial 89, [14, 64, 112], ⟨234, true, (440791/1000000)⟩⟩, ⟨.polynomial 0, [15, 114, 109], ⟨238, true, (161243/500000)⟩⟩, ⟨.polynomial 112, [114, 20, 30], ⟨134, true, (709477/1000000)⟩⟩, ⟨.polynomial 56, [115, 112, 30], ⟨347, true, (217867/500000)⟩⟩, ⟨.polynomial 91, [116, 111, 30], ⟨349, true, (456019/1000000)⟩⟩, ⟨.polynomial 57, [23, 113, 65], ⟨138, true, (457467/1000000)⟩⟩, ⟨.polynomial 58, [18, 112, 39], ⟨139, true, (188283/500000)⟩⟩]
def state71 : List Endpoint := [⟨139, true, (188283/500000)⟩, ⟨138, true, (457467/1000000)⟩, ⟨349, true, (456019/1000000)⟩, ⟨347, true, (217867/500000)⟩, ⟨134, true, (709477/1000000)⟩, ⟨238, true, (161243/500000)⟩, ⟨234, true, (440791/1000000)⟩, ⟨58, true, (246967/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨139, true, (188283/500000)⟩, ⟨138, true, (457467/1000000)⟩, ⟨349, true, (456019/1000000)⟩, ⟨347, true, (217867/500000)⟩, ⟨134, true, (709477/1000000)⟩, ⟨238, true, (161243/500000)⟩, ⟨234, true, (440791/1000000)⟩, ⟨58, true, (246967/500000)⟩, ⟨56, true, (112407/250000)⟩, ⟨45, true, (3927/12500)⟩, ⟨39, true, (258549/500000)⟩, ⟨38, true, (358881/1000000)⟩, ⟨357, false, (458669/1000000)⟩, ⟨35, true, (651109/1000000)⟩, ⟨34, true, (31841/62500)⟩, ⟨25, true, (321991/1000000)⟩, ⟨37, true, (162413/500000)⟩, ⟨457, false, (125291/500000)⟩, ⟨237, true, (372071/1000000)⟩, ⟨456, false, (181339/500000)⟩, ⟨46, false, (71511/125000)⟩, ⟨579, true, (104587/1000000)⟩, ⟨478, true, (12167/62500)⟩, ⟨689, true, (192273/1000000)⟩, ⟨678, true, (153411/1000000)⟩, ⟨167, true, (60143/500000)⟩, ⟨467, true, (124867/500000)⟩, ⟨146, true, (243409/500000)⟩, ⟨136, false, (70359/250000)⟩, ⟨67, true, (201399/1000000)⟩, ⟨46, true, (70829/250000)⟩, ⟨457, true, (801/6250)⟩, ⟨179, true, (61877/500000)⟩, ⟨578, true, (11491/62500)⟩, ⟨467, false, (429019/1000000)⟩, ⟨378, false, (93487/200000)⟩, ⟨145, false, (149347/500000)⟩, ⟨123, true, (439839/1000000)⟩, ⟨357, true, (233283/1000000)⟩, ⟨358, true, (181747/1000000)⟩, ⟨126, true, (334483/1000000)⟩, ⟨148, false, (673421/1000000)⟩, ⟨137, false, (356547/1000000)⟩, ⟨13, true, (274543/1000000)⟩, ⟨278, true, (346411/1000000)⟩, ⟨168, true, (29351/125000)⟩, ⟨68, true, (132741/1000000)⟩, ⟨157, true, (99427/1000000)⟩, ⟨149, true, (139891/1000000)⟩, ⟨789, true, (139971/1000000)⟩, ⟨59, true, (64307/500000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 24, 26, 27, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 50, 51, 52, 57, 58, 63, 65, 67, 68, 69, 70, 72, 76, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 59, [81, 80, 24], ⟨378, true, (339411/1000000)⟩⟩, ⟨.polynomial 60, [81, 80, 24], ⟨389, true, (378273/1000000)⟩⟩, ⟨.polynomial 61, [76, 24, 73], ⟨148, true, (5948/15625)⟩⟩, ⟨.polynomial 62, [50, 36, 74], ⟨158, true, (376283/1000000)⟩⟩, ⟨.polynomial 63, [29, 36, 74], ⟨169, true, (4213/12500)⟩⟩, ⟨.polynomial 64, [76, 37, 54], ⟨189, true, (14269/40000)⟩⟩, ⟨.polynomial 104, [100, 15, 21, 20, 74], ⟨24, true, (27561/125000)⟩⟩, ⟨.polynomial 105, [20, 95, 50, 57, 73], ⟨15, true, (57107/500000)⟩⟩]
def state72 : List Endpoint := [⟨15, true, (57107/500000)⟩, ⟨24, true, (27561/125000)⟩, ⟨189, true, (14269/40000)⟩, ⟨169, true, (4213/12500)⟩, ⟨158, true, (376283/1000000)⟩, ⟨148, true, (5948/15625)⟩, ⟨389, true, (378273/1000000)⟩, ⟨378, true, (339411/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 113, [24, 58, 18, 98, 76], ⟨79, true, (10253/100000)⟩⟩, ⟨.polynomial 66, [103, 48, 22, 14, 76], ⟨235, true, (80747/200000)⟩⟩, ⟨.polynomial 93, [26, 90, 21, 91, 45], ⟨36, true, (136029/1000000)⟩⟩, ⟨.polynomial 120, [17, 11, 48, 13, 70], ⟨239, true, (418213/1000000)⟩⟩, ⟨.polynomial 67, [30, 92, 17, 93, 47], ⟨236, true, (138187/1000000)⟩⟩, ⟨.polynomial 6, [27, 10, 105, 96, 72], ⟨48, true, (125433/500000)⟩⟩, ⟨.polynomial 69, [90, 62, 89, 11, 50], ⟨489, true, (1013/6250)⟩⟩, ⟨.polynomial 114, [28, 91, 24, 54, 80], ⟨345, true, (33557/250000)⟩⟩]
def state73 : List Endpoint := [⟨345, true, (33557/250000)⟩, ⟨489, true, (1013/6250)⟩, ⟨48, true, (125433/500000)⟩, ⟨236, true, (138187/1000000)⟩, ⟨239, true, (418213/1000000)⟩, ⟨36, true, (136029/1000000)⟩, ⟨235, true, (80747/200000)⟩, ⟨79, true, (10253/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 70, [25, 88, 8, 91, 52], ⟨59, true, (2084/15625)⟩⟩, ⟨.polynomial 8, [1, 89, 99, 92, 53], ⟨359, true, (52167/250000)⟩⟩, ⟨.polynomial 71, [94, 90, 93, 14, 54], ⟨589, true, (146113/1000000)⟩⟩, ⟨.polynomial 12, [23, 90, 20, 93, 60], ⟨137, true, (32231/200000)⟩⟩, ⟨.polynomial 115, [104, 45, 101, 47, 54], ⟨136, true, (32901/250000)⟩⟩, ⟨.polynomial 74, [105, 16, 100, 48, 49], ⟨469, true, (136121/500000)⟩⟩, ⟨.polynomial 121, [38, 108, 112, 40, 34], ⟨27, true, (141303/1000000)⟩⟩, ⟨.polynomial 106, [26, 94, 22, 97, 65], ⟨478, true, (40437/200000)⟩⟩]
def state74 : List Endpoint := [⟨478, true, (40437/200000)⟩, ⟨27, true, (141303/1000000)⟩, ⟨469, true, (136121/500000)⟩, ⟨136, true, (32901/250000)⟩, ⟨137, true, (32231/200000)⟩, ⟨589, true, (146113/1000000)⟩, ⟨359, true, (52167/250000)⟩, ⟨59, true, (2084/15625)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 15, [109, 23, 68, 104, 85], ⟨678, true, (15397/100000)⟩⟩, ⟨.polynomial 95, [31, 8, 27, 40, 13, 34, 93], ⟨249, true, (192249/500000)⟩⟩, ⟨.polynomial 96, [63, 116, 6, 41, 44, 18, 94], ⟨127, true, (77177/500000)⟩⟩, ⟨.polynomial 122, [98, 40, 26, 19, 28, 117, 92], ⟨137, true, (40463/250000)⟩⟩, ⟨.polynomial 77, [27, 11, 26, 118, 106, 35, 96], ⟨789, true, (144193/1000000)⟩⟩, ⟨.polynomial 19, [33, 114, 26, 16, 112, 69, 86], ⟨246, true, (43389/200000)⟩⟩, ⟨.polynomial 116, [38, 113, 76, 14, 37, 114, 99], ⟨568, true, (125777/1000000)⟩⟩, ⟨.polynomial 98, [76, 33, 25, 115, 26, 114, 90], ⟨689, true, (3059/15625)⟩⟩]
def state75 : List Endpoint := [⟨689, true, (3059/15625)⟩, ⟨568, true, (125777/1000000)⟩, ⟨246, true, (43389/200000)⟩, ⟨789, true, (144193/1000000)⟩, ⟨137, true, (40463/250000)⟩, ⟨127, true, (77177/500000)⟩, ⟨249, true, (192249/500000)⟩, ⟨678, true, (15397/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨689, true, (3059/15625)⟩, ⟨568, true, (125777/1000000)⟩, ⟨246, true, (43389/200000)⟩, ⟨789, true, (144193/1000000)⟩, ⟨137, true, (40463/250000)⟩, ⟨127, true, (77177/500000)⟩, ⟨249, true, (192249/500000)⟩, ⟨678, true, (15397/100000)⟩, ⟨478, true, (40437/200000)⟩, ⟨27, true, (141303/1000000)⟩, ⟨469, true, (136121/500000)⟩, ⟨136, true, (32901/250000)⟩, ⟨589, true, (146113/1000000)⟩, ⟨359, true, (52167/250000)⟩, ⟨59, true, (2084/15625)⟩, ⟨489, true, (1013/6250)⟩, ⟨48, true, (125433/500000)⟩, ⟨236, true, (138187/1000000)⟩, ⟨36, true, (136029/1000000)⟩, ⟨235, true, (80747/200000)⟩, ⟨79, true, (10253/100000)⟩, ⟨24, true, (27561/125000)⟩, ⟨189, true, (14269/40000)⟩, ⟨169, true, (4213/12500)⟩, ⟨389, true, (378273/1000000)⟩, ⟨378, true, (339411/1000000)⟩, ⟨139, true, (188283/500000)⟩, ⟨138, true, (457467/1000000)⟩, ⟨347, true, (217867/500000)⟩, ⟨134, true, (709477/1000000)⟩, ⟨234, true, (440791/1000000)⟩, ⟨45, true, (3927/12500)⟩, ⟨357, false, (458669/1000000)⟩, ⟨35, true, (651109/1000000)⟩, ⟨34, true, (31841/62500)⟩, ⟨25, true, (321991/1000000)⟩, ⟨37, true, (162413/500000)⟩, ⟨457, false, (125291/500000)⟩, ⟨237, true, (372071/1000000)⟩, ⟨456, false, (181339/500000)⟩, ⟨46, false, (71511/125000)⟩, ⟨579, true, (104587/1000000)⟩, ⟨467, true, (124867/500000)⟩, ⟨146, true, (243409/500000)⟩, ⟨67, true, (201399/1000000)⟩, ⟨46, true, (70829/250000)⟩, ⟨457, true, (801/6250)⟩, ⟨578, true, (11491/62500)⟩, ⟨123, true, (439839/1000000)⟩, ⟨357, true, (233283/1000000)⟩, ⟨13, true, (274543/1000000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 30, 31, 32, 33, 35, 36, 38, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 58, 59, 61, 62, 63, 65, 69, 70, 75, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 107, [77, 78, 72, 28, 75, 4, 32], ⟨149, true, (146209/1000000)⟩⟩, ⟨.polynomial 80, [95, 47, 20, 92, 36, 29, 69], ⟨247, true, (54127/250000)⟩⟩, ⟨.polynomial 108, [52, 43, 28, 92, 90, 51, 68], ⟨157, true, (101783/1000000)⟩⟩, ⟨.polynomial 25, [97, 4, 36, 88, 38, 83, 65], ⟨68, true, (3393/25000)⟩⟩, ⟨.polynomial 27, [33, 89, 91, 84, 52, 77, 67], ⟨168, true, (237477/1000000)⟩⟩, ⟨.polynomial 28, [39, 76, 97, 30, 55, 13, 64], ⟨78, true, (14089/62500)⟩⟩, ⟨.polynomial 29, [36, 77, 93, 31, 54, 14, 65], ⟨278, true, (177891/500000)⟩⟩, ⟨.polynomial 30, [37, 29, 94, 31, 55, 22, 66], ⟨289, true, (492049/1000000)⟩⟩]
def state76 : List Endpoint := [⟨289, true, (492049/1000000)⟩, ⟨278, true, (177891/500000)⟩, ⟨78, true, (14089/62500)⟩, ⟨168, true, (237477/1000000)⟩, ⟨68, true, (3393/25000)⟩, ⟨157, true, (101783/1000000)⟩, ⟨247, true, (54127/250000)⟩, ⟨149, true, (146209/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 99, [62, 101, 56], ⟨13, true, (283839/1000000)⟩⟩, ⟨.polynomial 123, [18, 99, 95], ⟨25, true, (327303/1000000)⟩⟩, ⟨.polynomial 100, [28, 55, 94], ⟨34, true, (102469/200000)⟩⟩, ⟨.polynomial 31, [29, 7, 91], ⟨38, true, (364749/1000000)⟩⟩, ⟨.polynomial 117, [48, 32, 90], ⟨39, true, (130089/250000)⟩⟩, ⟨.polynomial 32, [103, 7, 60], ⟨58, true, (12557/25000)⟩⟩, ⟨.polynomial 33, [31, 16, 98], ⟨234, true, (112033/250000)⟩⟩, ⟨.polynomial 124, [63, 70, 26], ⟨126, true, (343199/1000000)⟩⟩]
def state77 : List Endpoint := [⟨126, true, (343199/1000000)⟩, ⟨234, true, (112033/250000)⟩, ⟨58, true, (12557/25000)⟩, ⟨39, true, (130089/250000)⟩, ⟨38, true, (364749/1000000)⟩, ⟨34, true, (102469/200000)⟩, ⟨25, true, (327303/1000000)⟩, ⟨13, true, (283839/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 83, [33, 101, 96], ⟨238, true, (324187/1000000)⟩⟩, ⟨.polynomial 118, [101, 28, 60], ⟨134, true, (355711/500000)⟩⟩, ⟨.polynomial 34, [77, 46, 92], ⟨137, false, (347761/1000000)⟩⟩, ⟨.polynomial 84, [78, 72, 46], ⟨148, false, (167007/250000)⟩⟩, ⟨.polynomial 36, [104, 99, 30], ⟨349, true, (229121/500000)⟩⟩, ⟨.polynomial 37, [32, 101, 16], ⟨138, true, (462081/1000000)⟩⟩, ⟨.polynomial 38, [103, 102, 29], ⟨378, true, (33997/100000)⟩⟩, ⟨.polynomial 39, [103, 102, 23], ⟨389, true, (23861/62500)⟩⟩]
def state78 : List Endpoint := [⟨389, true, (23861/62500)⟩, ⟨378, true, (33997/100000)⟩, ⟨138, true, (462081/1000000)⟩, ⟨349, true, (229121/500000)⟩, ⟨148, false, (167007/250000)⟩, ⟨137, false, (347761/1000000)⟩, ⟨134, true, (355711/500000)⟩, ⟨238, true, (324187/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 40, [98, 32, 95], ⟨148, true, (77637/200000)⟩⟩, ⟨.polynomial 86, [2, 57], ⟨358, true, (93771/500000)⟩⟩, ⟨.polynomial 45, [54, 86], ⟨357, true, (238083/1000000)⟩⟩, ⟨.polynomial 109, [69, 66], ⟨567, true, (161197/1000000)⟩⟩, ⟨.polynomial 47, [13], ⟨123, true, (112033/250000)⟩⟩, ⟨.polynomial 48, [11], ⟨145, false, (144289/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [98, 3, 120, 66, 17, 44], ⟨79, true, (327/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [99, 4, 121, 67, 100, 91], ⟨347, false, (611191/1000000)⟩⟩]
def state79 : List Endpoint := [⟨347, false, (611191/1000000)⟩, ⟨79, true, (327/3125)⟩, ⟨145, false, (144289/500000)⟩, ⟨123, true, (112033/250000)⟩, ⟨567, true, (161197/1000000)⟩, ⟨357, true, (238083/1000000)⟩, ⟨358, true, (93771/500000)⟩, ⟨148, true, (77637/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [100, 5, 122, 68, 99, 90], ⟨378, false, (466041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,6, false⟩, [101, 6, 123, 69, 73, 117, 72], ⟨467, false, (423913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [100, 112, 3, 70, 20, 8, 46], ⟨578, true, (95371/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [86, 7, 79, 125, 123, 107, 58], ⟨179, true, (31007/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [100, 39, 5, 30, 67, 112, 111], ⟨457, true, (129383/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [98, 117, 122, 54, 58, 26, 53], ⟨46, true, (59229/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [99, 118, 123, 55, 47, 74, 32], ⟨67, true, (105283/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [100, 119, 124, 56, 126, 21, 14], ⟨146, true, (246967/500000)⟩⟩]
def state80 : List Endpoint := [⟨146, true, (246967/500000)⟩, ⟨67, true, (105283/500000)⟩, ⟨46, true, (59229/200000)⟩, ⟨457, true, (129383/1000000)⟩, ⟨179, true, (31007/250000)⟩, ⟨578, true, (95371/500000)⟩, ⟨467, false, (423913/1000000)⟩, ⟨378, false, (466041/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨146, true, (246967/500000)⟩, ⟨67, true, (105283/500000)⟩, ⟨46, true, (59229/200000)⟩, ⟨457, true, (129383/1000000)⟩, ⟨179, true, (31007/250000)⟩, ⟨578, true, (95371/500000)⟩, ⟨467, false, (423913/1000000)⟩, ⟨378, false, (466041/1000000)⟩, ⟨347, false, (611191/1000000)⟩, ⟨79, true, (327/3125)⟩, ⟨145, false, (144289/500000)⟩, ⟨123, true, (112033/250000)⟩, ⟨567, true, (161197/1000000)⟩, ⟨357, true, (238083/1000000)⟩, ⟨358, true, (93771/500000)⟩, ⟨148, true, (77637/200000)⟩, ⟨389, true, (23861/62500)⟩, ⟨378, true, (33997/100000)⟩, ⟨138, true, (462081/1000000)⟩, ⟨349, true, (229121/500000)⟩, ⟨148, false, (167007/250000)⟩, ⟨137, false, (347761/1000000)⟩, ⟨134, true, (355711/500000)⟩, ⟨238, true, (324187/1000000)⟩, ⟨126, true, (343199/1000000)⟩, ⟨234, true, (112033/250000)⟩, ⟨38, true, (364749/1000000)⟩, ⟨25, true, (327303/1000000)⟩, ⟨13, true, (283839/1000000)⟩, ⟨289, true, (492049/1000000)⟩, ⟨278, true, (177891/500000)⟩, ⟨78, true, (14089/62500)⟩, ⟨168, true, (237477/1000000)⟩, ⟨68, true, (3393/25000)⟩, ⟨157, true, (101783/1000000)⟩, ⟨247, true, (54127/250000)⟩, ⟨149, true, (146209/1000000)⟩, ⟨246, true, (43389/200000)⟩, ⟨789, true, (144193/1000000)⟩, ⟨137, true, (40463/250000)⟩, ⟨127, true, (77177/500000)⟩, ⟨249, true, (192249/500000)⟩, ⟨478, true, (40437/200000)⟩, ⟨359, true, (52167/250000)⟩, ⟨59, true, (2084/15625)⟩, ⟨489, true, (1013/6250)⟩, ⟨236, true, (138187/1000000)⟩, ⟨347, true, (217867/500000)⟩, ⟨35, true, (651109/1000000)⟩, ⟨37, true, (162413/500000)⟩, ⟨457, false, (125291/500000)⟩, ⟨237, true, (372071/1000000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 48, 53, 54, 55, 57, 68, 73, 76, 77, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [62, 80, 85, 46, 35, 47, 42], ⟨467, true, (257833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [63, 81, 86, 47, 42, 20, 46], ⟨469, true, (34813/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [64, 82, 87, 48, 42, 41, 74], ⟨167, true, (122231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [65, 83, 88, 49, 33, 20], ⟨678, true, (781/5000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [66, 84, 89, 50, 33, 20], ⟨689, true, (98089/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [65, 79, 44, 52, 88, 20], ⟨478, true, (202847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 80, 45, 53, 49, 81, 79], ⟨579, true, (13159/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,4, false⟩, [15, 6, 88, 91, 77, 98], ⟨46, false, (569751/1000000)⟩⟩]
def state81 : List Endpoint := [⟨46, false, (569751/1000000)⟩, ⟨579, true, (13159/125000)⟩, ⟨478, true, (202847/1000000)⟩, ⟨689, true, (98089/500000)⟩, ⟨678, true, (781/5000)⟩, ⟨167, true, (122231/1000000)⟩, ⟨469, true, (34813/125000)⟩, ⟨467, true, (257833/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [16, 7, 89, 92, 30, 47], ⟨136, true, (132879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [17, 8, 90, 93, 70, 59], ⟨456, false, (90237/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [17, 6, 90, 91, 59, 36], ⟨36, true, (68803/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [18, 7, 91, 92, 62, 34], ⟨236, true, (6947/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [32, 84, 6, 86, 37, 23, 35], ⟨237, true, (189539/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [33, 85, 7, 87, 35, 31], ⟨137, true, (16337/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,5, true⟩, [34, 86, 8, 88, 24, 67], ⟨457, false, (121447/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [72, 87, 20, 49, 63, 43, 41], ⟨37, true, (83797/250000)⟩⟩]
def state82 : List Endpoint := [⟨37, true, (83797/250000)⟩, ⟨457, false, (121447/500000)⟩, ⟨137, true, (16337/100000)⟩, ⟨237, true, (189539/500000)⟩, ⟨236, true, (6947/50000)⟩, ⟨36, true, (68803/500000)⟩, ⟨456, false, (90237/250000)⟩, ⟨136, true, (132879/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 53, [5, 18, 100], ⟨34, true, (526751/1000000)⟩⟩, ⟨.polynomial 87, [1, 107, 30], ⟨35, true, (666271/1000000)⟩⟩, ⟨.polynomial 87, [87, 2, 108], ⟨357, false, (448307/1000000)⟩⟩, ⟨.polynomial 88, [8, 52, 99], ⟨38, true, (183163/500000)⟩⟩, ⟨.polynomial 110, [4, 29, 98], ⟨39, true, (133207/250000)⟩⟩, ⟨.polynomial 54, [112, 111, 24], ⟨45, true, (315383/1000000)⟩⟩, ⟨.polynomial 111, [112, 23, 34], ⟨56, true, (464763/1000000)⟩⟩, ⟨.polynomial 55, [113, 54, 28], ⟨58, true, (254583/500000)⟩⟩]
def state83 : List Endpoint := [⟨58, true, (254583/500000)⟩, ⟨56, true, (464763/1000000)⟩, ⟨45, true, (315383/1000000)⟩, ⟨39, true, (133207/250000)⟩, ⟨38, true, (183163/500000)⟩, ⟨357, false, (448307/1000000)⟩, ⟨35, true, (666271/1000000)⟩, ⟨34, true, (526751/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 89, [12, 61, 108], ⟨234, true, (89777/200000)⟩⟩, ⟨.polynomial 0, [13, 110, 105], ⟨238, true, (16247/50000)⟩⟩, ⟨.polynomial 112, [110, 17, 26], ⟨134, true, (719813/1000000)⟩⟩, ⟨.polynomial 56, [111, 108, 26], ⟨347, true, (443833/1000000)⟩⟩, ⟨.polynomial 91, [112, 107, 26], ⟨349, true, (58063/125000)⟩⟩, ⟨.polynomial 57, [20, 109, 61], ⟨138, true, (115839/250000)⟩⟩, ⟨.polynomial 58, [16, 108, 34], ⟨139, true, (190199/500000)⟩⟩, ⟨.polynomial 59, [112, 111, 27], ⟨378, true, (1711/5000)⟩⟩]
def state84 : List Endpoint := [⟨378, true, (1711/5000)⟩, ⟨139, true, (190199/500000)⟩, ⟨138, true, (115839/250000)⟩, ⟨349, true, (58063/125000)⟩, ⟨347, true, (443833/1000000)⟩, ⟨134, true, (719813/1000000)⟩, ⟨238, true, (16247/50000)⟩, ⟨234, true, (89777/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨378, true, (1711/5000)⟩, ⟨139, true, (190199/500000)⟩, ⟨138, true, (115839/250000)⟩, ⟨349, true, (58063/125000)⟩, ⟨347, true, (443833/1000000)⟩, ⟨134, true, (719813/1000000)⟩, ⟨238, true, (16247/50000)⟩, ⟨234, true, (89777/200000)⟩, ⟨58, true, (254583/500000)⟩, ⟨56, true, (464763/1000000)⟩, ⟨45, true, (315383/1000000)⟩, ⟨39, true, (133207/250000)⟩, ⟨38, true, (183163/500000)⟩, ⟨357, false, (448307/1000000)⟩, ⟨35, true, (666271/1000000)⟩, ⟨34, true, (526751/1000000)⟩, ⟨37, true, (83797/250000)⟩, ⟨457, false, (121447/500000)⟩, ⟨237, true, (189539/500000)⟩, ⟨456, false, (90237/250000)⟩, ⟨46, false, (569751/1000000)⟩, ⟨579, true, (13159/125000)⟩, ⟨478, true, (202847/1000000)⟩, ⟨689, true, (98089/500000)⟩, ⟨167, true, (122231/1000000)⟩, ⟨467, true, (257833/1000000)⟩, ⟨146, true, (246967/500000)⟩, ⟨67, true, (105283/500000)⟩, ⟨46, true, (59229/200000)⟩, ⟨457, true, (129383/1000000)⟩, ⟨179, true, (31007/250000)⟩, ⟨578, true, (95371/500000)⟩, ⟨467, false, (423913/1000000)⟩, ⟨378, false, (466041/1000000)⟩, ⟨145, false, (144289/500000)⟩, ⟨123, true, (112033/250000)⟩, ⟨357, true, (238083/1000000)⟩, ⟨358, true, (93771/500000)⟩, ⟨148, false, (167007/250000)⟩, ⟨137, false, (347761/1000000)⟩, ⟨126, true, (343199/1000000)⟩, ⟨25, true, (327303/1000000)⟩, ⟨13, true, (283839/1000000)⟩, ⟨278, true, (177891/500000)⟩, ⟨168, true, (237477/1000000)⟩, ⟨68, true, (3393/25000)⟩, ⟨157, true, (101783/1000000)⟩, ⟨149, true, (146209/1000000)⟩, ⟨789, true, (144193/1000000)⟩, ⟨59, true, (2084/15625)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 46, 52, 53, 56, 59, 60, 62, 64, 65, 66, 68, 70, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 60, [78, 77, 23], ⟨389, true, (191089/500000)⟩⟩, ⟨.polynomial 61, [73, 23, 71], ⟨148, true, (388847/1000000)⟩⟩, ⟨.polynomial 62, [48, 33, 72], ⟨158, true, (15421/40000)⟩⟩, ⟨.polynomial 63, [27, 33, 72], ⟨169, true, (339259/1000000)⟩⟩, ⟨.polynomial 64, [74, 34, 52], ⟨189, true, (361221/1000000)⟩⟩, ⟨.polynomial 104, [97, 15, 46, 20, 72], ⟨24, true, (57541/250000)⟩⟩, ⟨.polynomial 105, [20, 92, 48, 55, 71], ⟨15, true, (7433/62500)⟩⟩, ⟨.polynomial 113, [23, 56, 18, 95, 74], ⟨79, true, (5377/50000)⟩⟩]
def state85 : List Endpoint := [⟨79, true, (5377/50000)⟩, ⟨15, true, (7433/62500)⟩, ⟨24, true, (57541/250000)⟩, ⟨189, true, (361221/1000000)⟩, ⟨169, true, (339259/1000000)⟩, ⟨158, true, (15421/40000)⟩, ⟨148, true, (388847/1000000)⟩, ⟨389, true, (191089/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 66, [100, 45, 22, 14, 74], ⟨235, true, (26019/62500)⟩⟩, ⟨.polynomial 93, [25, 87, 21, 88, 42], ⟨36, true, (139989/1000000)⟩⟩, ⟨.polynomial 120, [17, 11, 45, 13, 68], ⟨239, true, (216153/500000)⟩⟩, ⟨.polynomial 67, [29, 89, 17, 90, 44], ⟨236, true, (140489/1000000)⟩⟩, ⟨.polynomial 125, [94, 10, 93, 38, 70], ⟨468, true, (93667/1000000)⟩⟩, ⟨.polynomial 69, [87, 60, 86, 11, 47], ⟨489, true, (10777/62500)⟩⟩, ⟨.polynomial 114, [28, 88, 24, 51, 78], ⟨345, true, (2159/15625)⟩⟩, ⟨.polynomial 70, [25, 86, 8, 88, 49], ⟨59, true, (27993/200000)⟩⟩]
def state86 : List Endpoint := [⟨59, true, (27993/200000)⟩, ⟨345, true, (2159/15625)⟩, ⟨489, true, (10777/62500)⟩, ⟨468, true, (93667/1000000)⟩, ⟨236, true, (140489/1000000)⟩, ⟨239, true, (216153/500000)⟩, ⟨36, true, (139989/1000000)⟩, ⟨235, true, (26019/62500)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 8, [1, 87, 96, 89, 50], ⟨359, true, (43451/200000)⟩⟩, ⟨.polynomial 71, [91, 88, 90, 14, 51], ⟨589, true, (77107/500000)⟩⟩, ⟨.polynomial 12, [23, 88, 20, 90, 56], ⟨137, true, (32943/200000)⟩⟩, ⟨.polynomial 115, [101, 43, 98, 45, 51], ⟨136, true, (135177/1000000)⟩⟩, ⟨.polynomial 121, [36, 104, 108, 38, 33], ⟨27, true, (37043/250000)⟩⟩, ⟨.polynomial 106, [25, 91, 21, 93, 60], ⟨478, true, (52551/250000)⟩⟩, ⟨.polynomial 15, [105, 22, 65, 100, 82], ⟨678, true, (1567/10000)⟩⟩, ⟨.polynomial 95, [30, 7, 26, 64, 12, 33, 90], ⟨249, true, (400691/1000000)⟩⟩]
def state87 : List Endpoint := [⟨249, true, (400691/1000000)⟩, ⟨678, true, (1567/10000)⟩, ⟨478, true, (52551/250000)⟩, ⟨27, true, (37043/250000)⟩, ⟨136, true, (135177/1000000)⟩, ⟨137, true, (32943/200000)⟩, ⟨589, true, (77107/500000)⟩, ⟨359, true, (43451/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 96, [59, 112, 5, 65, 42, 17, 91], ⟨127, true, (40123/250000)⟩⟩, ⟨.polynomial 122, [95, 39, 25, 18, 27, 113, 89], ⟨137, true, (16629/100000)⟩⟩, ⟨.polynomial 77, [26, 10, 25, 114, 102, 34, 93], ⟨789, true, (7461/50000)⟩⟩, ⟨.polynomial 19, [32, 110, 25, 15, 108, 67, 83], ⟨246, true, (222447/1000000)⟩⟩, ⟨.polynomial 116, [37, 109, 73, 13, 36, 110, 96], ⟨568, true, (130257/1000000)⟩⟩, ⟨.polynomial 98, [73, 32, 24, 111, 25, 110, 87], ⟨689, true, (12511/62500)⟩⟩, ⟨.polynomial 107, [105, 106, 101, 34, 103, 4, 43], ⟨149, true, (152189/1000000)⟩⟩, ⟨.polynomial 80, [123, 60, 22, 120, 72, 35, 98], ⟨247, true, (223637/1000000)⟩⟩]
def state88 : List Endpoint := [⟨247, true, (223637/1000000)⟩, ⟨149, true, (152189/1000000)⟩, ⟨689, true, (12511/62500)⟩, ⟨568, true, (130257/1000000)⟩, ⟨246, true, (222447/1000000)⟩, ⟨789, true, (7461/50000)⟩, ⟨137, true, (16629/100000)⟩, ⟨127, true, (40123/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 108, [74, 53, 33, 120, 118, 68, 97], ⟨157, true, (104129/1000000)⟩⟩, ⟨.polynomial 126, [48, 103, 114, 120, 45, 105, 72], ⟨48, true, (263701/1000000)⟩⟩, ⟨.polynomial 25, [126, 5, 48, 117, 75, 112, 95], ⟨68, true, (69401/500000)⟩⟩, ⟨.polynomial 27, [40, 118, 120, 113, 70, 22, 97], ⟨168, true, (48111/200000)⟩⟩, ⟨.polynomial 28, [51, 106, 126, 36, 78, 14, 94], ⟨78, true, (29111/125000)⟩⟩, ⟨.polynomial 29, [44, 107, 122, 37, 72, 15, 95], ⟨278, true, (364359/1000000)⟩⟩, ⟨.polynomial 30, [45, 33, 123, 37, 73, 24, 96], ⟨289, true, (25343/50000)⟩⟩, ⟨.polynomial 99, [92, 130, 74], ⟨13, true, (73033/250000)⟩⟩]
def state89 : List Endpoint := [⟨13, true, (73033/250000)⟩, ⟨289, true, (25343/50000)⟩, ⟨278, true, (364359/1000000)⟩, ⟨78, true, (29111/125000)⟩, ⟨168, true, (48111/200000)⟩, ⟨68, true, (69401/500000)⟩, ⟨48, true, (263701/1000000)⟩, ⟨157, true, (104129/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨13, true, (73033/250000)⟩, ⟨289, true, (25343/50000)⟩, ⟨278, true, (364359/1000000)⟩, ⟨78, true, (29111/125000)⟩, ⟨168, true, (48111/200000)⟩, ⟨68, true, (69401/500000)⟩, ⟨48, true, (263701/1000000)⟩, ⟨157, true, (104129/1000000)⟩, ⟨247, true, (223637/1000000)⟩, ⟨149, true, (152189/1000000)⟩, ⟨689, true, (12511/62500)⟩, ⟨246, true, (222447/1000000)⟩, ⟨789, true, (7461/50000)⟩, ⟨137, true, (16629/100000)⟩, ⟨127, true, (40123/250000)⟩, ⟨249, true, (400691/1000000)⟩, ⟨678, true, (1567/10000)⟩, ⟨478, true, (52551/250000)⟩, ⟨27, true, (37043/250000)⟩, ⟨136, true, (135177/1000000)⟩, ⟨589, true, (77107/500000)⟩, ⟨359, true, (43451/200000)⟩, ⟨59, true, (27993/200000)⟩, ⟨345, true, (2159/15625)⟩, ⟨489, true, (10777/62500)⟩, ⟨236, true, (140489/1000000)⟩, ⟨36, true, (139989/1000000)⟩, ⟨79, true, (5377/50000)⟩, ⟨24, true, (57541/250000)⟩, ⟨169, true, (339259/1000000)⟩, ⟨138, true, (115839/250000)⟩, ⟨349, true, (58063/125000)⟩, ⟨347, true, (443833/1000000)⟩, ⟨45, true, (315383/1000000)⟩, ⟨357, false, (448307/1000000)⟩, ⟨35, true, (666271/1000000)⟩, ⟨37, true, (83797/250000)⟩, ⟨457, false, (121447/500000)⟩, ⟨237, true, (189539/500000)⟩, ⟨456, false, (90237/250000)⟩, ⟨46, false, (569751/1000000)⟩, ⟨467, true, (257833/1000000)⟩, ⟨146, true, (246967/500000)⟩, ⟨67, true, (105283/500000)⟩, ⟨46, true, (59229/200000)⟩, ⟨578, true, (95371/500000)⟩, ⟨123, true, (112033/250000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 30, 32, 34, 36, 42, 43, 44, 50, 53, 54, 56, 57, 58, 59, 60, 65, 66, 67, 68, 71, 75, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 123, [18, 85, 81], ⟨25, true, (83543/250000)⟩⟩, ⟨.polynomial 100, [27, 45, 80], ⟨34, true, (264567/500000)⟩⟩, ⟨.polynomial 31, [28, 7, 77], ⟨38, true, (371791/1000000)⟩⟩, ⟨.polynomial 117, [39, 30, 76], ⟨39, true, (33483/62500)⟩⟩, ⟨.polynomial 32, [89, 7, 49], ⟨58, true, (51663/100000)⟩⟩, ⟨.polynomial 33, [30, 16, 84], ⟨234, true, (7124/15625)⟩⟩, ⟨.polynomial 124, [52, 57, 25], ⟨126, true, (71013/200000)⟩⟩, ⟨.polynomial 83, [32, 87, 82], ⟨238, true, (326489/1000000)⟩⟩]
def state90 : List Endpoint := [⟨238, true, (326489/1000000)⟩, ⟨126, true, (71013/200000)⟩, ⟨234, true, (7124/15625)⟩, ⟨58, true, (51663/100000)⟩, ⟨39, true, (33483/62500)⟩, ⟨38, true, (371791/1000000)⟩, ⟨34, true, (264567/500000)⟩, ⟨25, true, (83543/250000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 118, [87, 27, 50], ⟨134, true, (722111/1000000)⟩⟩, ⟨.polynomial 34, [64, 41, 78], ⟨137, false, (169831/500000)⟩⟩, ⟨.polynomial 84, [65, 59, 40], ⟨148, false, (662139/1000000)⟩⟩, ⟨.polynomial 37, [30, 86, 15], ⟨138, true, (117183/250000)⟩⟩, ⟨.polynomial 38, [88, 87, 28], ⟨378, true, (3427/10000)⟩⟩, ⟨.polynomial 39, [88, 87, 23], ⟨389, true, (6034/15625)⟩⟩, ⟨.polynomial 40, [83, 31, 81], ⟨148, true, (99051/250000)⟩⟩, ⟨.polynomial 86, [2, 49], ⟨358, true, (192519/1000000)⟩⟩]
def state91 : List Endpoint := [⟨358, true, (192519/1000000)⟩, ⟨148, true, (99051/250000)⟩, ⟨389, true, (6034/15625)⟩, ⟨378, true, (3427/10000)⟩, ⟨138, true, (117183/250000)⟩, ⟨148, false, (662139/1000000)⟩, ⟨137, false, (169831/500000)⟩, ⟨134, true, (722111/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 45, [48, 72], ⟨357, true, (242509/1000000)⟩⟩, ⟨.polynomial 109, [58, 56], ⟨567, true, (166861/1000000)⟩⟩, ⟨.polynomial 47, [12], ⟨123, true, (7124/15625)⟩⟩, ⟨.polynomial 48, [10], ⟨145, false, (277889/1000000)⟩⟩, ⟨.polynomial 119, [43], ⟨135, false, (13466/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [85, 4, 106, 57, 17, 43], ⟨79, true, (3449/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [86, 5, 107, 58, 87, 78], ⟨347, false, (303377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [87, 6, 108, 59, 86, 77], ⟨378, false, (464883/1000000)⟩⟩]
def state92 : List Endpoint := [⟨378, false, (464883/1000000)⟩, ⟨347, false, (303377/500000)⟩, ⟨79, true, (3449/31250)⟩, ⟨135, false, (13466/15625)⟩, ⟨145, false, (277889/1000000)⟩, ⟨123, true, (7124/15625)⟩, ⟨567, true, (166861/1000000)⟩, ⟨357, true, (242509/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,6, false⟩, [88, 7, 109, 60, 64, 103, 63], ⟨467, false, (20979/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, false⟩, [89, 8, 110, 61, 86, 79], ⟨578, false, (99509/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [88, 99, 4, 62, 21, 10, 46], ⟨578, true, (199407/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [74, 9, 70, 112, 110, 95, 56], ⟨179, true, (124311/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [88, 40, 6, 31, 61, 99, 98], ⟨457, true, (130859/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [86, 104, 109, 54, 57, 27, 35], ⟨46, true, (154329/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [87, 105, 110, 55, 48, 66, 33], ⟨67, true, (218889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [88, 106, 111, 56, 113, 22, 16], ⟨146, true, (500753/1000000)⟩⟩]
def state93 : List Endpoint := [⟨146, true, (500753/1000000)⟩, ⟨67, true, (218889/1000000)⟩, ⟨46, true, (154329/500000)⟩, ⟨457, true, (130859/1000000)⟩, ⟨179, true, (124311/1000000)⟩, ⟨578, true, (199407/1000000)⟩, ⟨578, false, (99509/200000)⟩, ⟨467, false, (20979/50000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [89, 107, 112, 57, 40, 64, 49], ⟨467, true, (26567/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [90, 108, 113, 58, 48, 64, 57], ⟨469, true, (289249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [91, 109, 114, 59, 48, 47, 101], ⟨167, true, (62303/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [92, 110, 115, 60, 37, 22], ⟨678, true, (79369/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [93, 111, 116, 61, 37, 22], ⟨689, true, (200491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [92, 5, 56, 116, 16, 17], ⟨156, false, (170081/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [93, 107, 51, 70, 116, 23], ⟨478, true, (105247/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [94, 108, 52, 71, 60, 109, 107], ⟨579, true, (13273/125000)⟩⟩]
def state94 : List Endpoint := [⟨579, true, (13273/125000)⟩, ⟨478, true, (105247/500000)⟩, ⟨156, false, (170081/250000)⟩, ⟨689, true, (200491/1000000)⟩, ⟨678, true, (79369/500000)⟩, ⟨167, true, (62303/500000)⟩, ⟨469, true, (289249/1000000)⟩, ⟨467, true, (26567/100000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨579, true, (13273/125000)⟩, ⟨478, true, (105247/500000)⟩, ⟨156, false, (170081/250000)⟩, ⟨689, true, (200491/1000000)⟩, ⟨678, true, (79369/500000)⟩, ⟨167, true, (62303/500000)⟩, ⟨469, true, (289249/1000000)⟩, ⟨467, true, (26567/100000)⟩, ⟨146, true, (500753/1000000)⟩, ⟨67, true, (218889/1000000)⟩, ⟨46, true, (154329/500000)⟩, ⟨457, true, (130859/1000000)⟩, ⟨179, true, (124311/1000000)⟩, ⟨578, true, (199407/1000000)⟩, ⟨578, false, (99509/200000)⟩, ⟨467, false, (20979/50000)⟩, ⟨378, false, (464883/1000000)⟩, ⟨347, false, (303377/500000)⟩, ⟨145, false, (277889/1000000)⟩, ⟨123, true, (7124/15625)⟩, ⟨567, true, (166861/1000000)⟩, ⟨357, true, (242509/1000000)⟩, ⟨358, true, (192519/1000000)⟩, ⟨138, true, (117183/250000)⟩, ⟨148, false, (662139/1000000)⟩, ⟨137, false, (169831/500000)⟩, ⟨134, true, (722111/1000000)⟩, ⟨238, true, (326489/1000000)⟩, ⟨126, true, (71013/200000)⟩, ⟨234, true, (7124/15625)⟩, ⟨38, true, (371791/1000000)⟩, ⟨25, true, (83543/250000)⟩, ⟨13, true, (73033/250000)⟩, ⟨278, true, (364359/1000000)⟩, ⟨78, true, (29111/125000)⟩, ⟨168, true, (48111/200000)⟩, ⟨68, true, (69401/500000)⟩, ⟨157, true, (104129/1000000)⟩, ⟨149, true, (152189/1000000)⟩, ⟨246, true, (222447/1000000)⟩, ⟨789, true, (7461/50000)⟩, ⟨137, true, (16629/100000)⟩, ⟨59, true, (27993/200000)⟩, ⟨35, true, (666271/1000000)⟩, ⟨37, true, (83797/250000)⟩, ⟨457, false, (121447/500000)⟩, ⟨237, true, (189539/500000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (57061/250000)⟩, ⟨158, false, (52010516277/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 37, 39, 40, 42, 43, 44, 45, 47, 49, 51, 52, 53, 62, 75, 76, 77, 78, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,4, false⟩, [17, 7, 76, 79, 65, 86], ⟨46, false, (28389/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [18, 8, 77, 80, 27, 42], ⟨136, true, (136169/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [19, 9, 78, 81, 58, 47], ⟨456, false, (44877/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [19, 7, 78, 79, 47, 33], ⟨36, true, (141431/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [20, 8, 79, 80, 50, 31], ⟨236, true, (35287/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [21, 9, 80, 81, 59, 19], ⟨568, false, (15463/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [30, 73, 7, 75, 35, 25, 33], ⟨237, true, (385821/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [31, 74, 8, 76, 33, 30], ⟨137, true, (83629/500000)⟩⟩]
def state95 : List Endpoint := [⟨137, true, (83629/500000)⟩, ⟨237, true, (385821/1000000)⟩, ⟨568, false, (15463/40000)⟩, ⟨236, true, (35287/250000)⟩, ⟨36, true, (141431/1000000)⟩, ⟨456, false, (44877/125000)⟩, ⟨136, true, (136169/1000000)⟩, ⟨46, false, (28389/50000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 4,5, true⟩, [32, 75, 9, 77, 26, 56], ⟨457, false, (234801/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [61, 76, 22, 46, 52, 41, 39], ⟨37, true, (344327/1000000)⟩⟩, ⟨.polynomial 53, [6, 20, 89], ⟨34, true, (543089/1000000)⟩⟩, ⟨.polynomial 87, [1, 96, 32], ⟨35, true, (169959/250000)⟩⟩, ⟨.polynomial 87, [76, 2, 97], ⟨357, false, (6862/15625)⟩⟩, ⟨.polynomial 88, [9, 49, 88], ⟨38, true, (373233/1000000)⟩⟩, ⟨.polynomial 54, [100, 99, 25], ⟨45, true, (316859/1000000)⟩⟩, ⟨.polynomial 111, [100, 24, 35], ⟨56, true, (383/800)⟩⟩]
def state96 : List Endpoint := [⟨56, true, (383/800)⟩, ⟨45, true, (316859/1000000)⟩, ⟨38, true, (373233/1000000)⟩, ⟨357, false, (6862/15625)⟩, ⟨35, true, (169959/250000)⟩, ⟨34, true, (543089/1000000)⟩, ⟨37, true, (344327/1000000)⟩, ⟨457, false, (234801/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 55, [101, 50, 29], ⟨58, true, (105059/200000)⟩⟩, ⟨.polynomial 89, [12, 56, 96], ⟨234, true, (91319/200000)⟩⟩, ⟨.polynomial 0, [13, 98, 93], ⟨238, true, (81787/250000)⟩⟩, ⟨.polynomial 112, [98, 17, 27], ⟨134, true, (364961/500000)⟩⟩, ⟨.polynomial 56, [99, 96, 27], ⟨347, true, (45167/100000)⟩⟩, ⟨.polynomial 91, [100, 95, 27], ⟨349, true, (475249/1000000)⟩⟩, ⟨.polynomial 57, [20, 97, 57], ⟨138, true, (117431/250000)⟩⟩, ⟨.polynomial 58, [15, 96, 35], ⟨139, true, (384569/1000000)⟩⟩]
def state97 : List Endpoint := [⟨139, true, (384569/1000000)⟩, ⟨138, true, (117431/250000)⟩, ⟨349, true, (475249/1000000)⟩, ⟨347, true, (45167/100000)⟩, ⟨134, true, (364961/500000)⟩, ⟨238, true, (81787/250000)⟩, ⟨234, true, (91319/200000)⟩, ⟨58, true, (105059/200000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 59, [100, 99, 28], ⟨378, true, (172369/500000)⟩⟩, ⟨.polynomial 60, [100, 99, 28], ⟨389, true, (386491/1000000)⟩⟩, ⟨.polynomial 61, [95, 27, 93], ⟨148, true, (198247/500000)⟩⟩, ⟨.polynomial 62, [64, 40, 94], ⟨158, true, (49567/125000)⟩⟩, ⟨.polynomial 63, [33, 40, 94], ⟨169, true, (341917/1000000)⟩⟩, ⟨.polynomial 64, [96, 41, 69], ⟨189, true, (366531/1000000)⟩⟩, ⟨.polynomial 104, [119, 15, 61, 19, 94], ⟨24, true, (120339/500000)⟩⟩, ⟨.polynomial 105, [19, 114, 63, 73, 93], ⟨15, true, (124043/1000000)⟩⟩]
def state98 : List Endpoint := [⟨15, true, (124043/1000000)⟩, ⟨24, true, (120339/500000)⟩, ⟨189, true, (366531/1000000)⟩, ⟨169, true, (341917/1000000)⟩, ⟨158, true, (49567/125000)⟩, ⟨148, true, (198247/500000)⟩, ⟨389, true, (386491/1000000)⟩, ⟨378, true, (172369/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 66, [121, 54, 20, 13, 95], ⟨235, true, (427643/1000000)⟩⟩, ⟨.polynomial 93, [23, 108, 19, 109, 49], ⟨36, true, (35887/250000)⟩⟩, ⟨.polynomial 120, [16, 10, 53, 12, 89], ⟨239, true, (8951/20000)⟩⟩, ⟨.polynomial 67, [28, 110, 16, 111, 51], ⟨236, true, (142629/1000000)⟩⟩, ⟨.polynomial 125, [115, 9, 114, 44, 91], ⟨468, true, (95201/1000000)⟩⟩, ⟨.polynomial 69, [108, 75, 107, 10, 55], ⟨489, true, (1469/8000)⟩⟩, ⟨.polynomial 114, [26, 109, 23, 60, 99], ⟨345, true, (14173/100000)⟩⟩, ⟨.polynomial 70, [24, 107, 7, 109, 57], ⟨59, true, (73777/500000)⟩⟩]
def state99 : List Endpoint := [⟨59, true, (73777/500000)⟩, ⟨345, true, (14173/100000)⟩, ⟨489, true, (1469/8000)⟩, ⟨468, true, (95201/1000000)⟩, ⟨236, true, (142629/1000000)⟩, ⟨239, true, (8951/20000)⟩, ⟨36, true, (35887/250000)⟩, ⟨235, true, (427643/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨59, true, (73777/500000)⟩, ⟨345, true, (14173/100000)⟩, ⟨489, true, (1469/8000)⟩, ⟨468, true, (95201/1000000)⟩, ⟨236, true, (142629/1000000)⟩, ⟨239, true, (8951/20000)⟩, ⟨36, true, (35887/250000)⟩, ⟨235, true, (427643/1000000)⟩, ⟨15, true, (124043/1000000)⟩, ⟨24, true, (120339/500000)⟩, ⟨189, true, (366531/1000000)⟩, ⟨169, true, (341917/1000000)⟩, ⟨158, true, (49567/125000)⟩, ⟨148, true, (198247/500000)⟩, ⟨389, true, (386491/1000000)⟩, ⟨378, true, (172369/500000)⟩, ⟨139, true, (384569/1000000)⟩, ⟨138, true, (117431/250000)⟩, ⟨349, true, (475249/1000000)⟩, ⟨347, true, (45167/100000)⟩, ⟨134, true, (364961/500000)⟩, ⟨234, true, (91319/200000)⟩, ⟨58, true, (105059/200000)⟩, ⟨56, true, (383/800)⟩, ⟨45, true, (316859/1000000)⟩, ⟨38, true, (373233/1000000)⟩, ⟨357, false, (6862/15625)⟩, ⟨35, true, (169959/250000)⟩, ⟨34, true, (543089/1000000)⟩, ⟨37, true, (344327/1000000)⟩, ⟨457, false, (234801/1000000)⟩, ⟨237, true, (385821/1000000)⟩, ⟨568, false, (15463/40000)⟩, ⟨456, false, (44877/125000)⟩, ⟨46, false, (28389/50000)⟩, ⟨579, true, (13273/125000)⟩, ⟨156, false, (170081/250000)⟩, ⟨167, true, (62303/500000)⟩, ⟨467, true, (26567/100000)⟩, ⟨146, true, (500753/1000000)⟩, ⟨67, true, (218889/1000000)⟩, ⟨46, true, (154329/500000)⟩, ⟨457, true, (130859/1000000)⟩, ⟨578, true, (199407/1000000)⟩, ⟨467, false, (20979/50000)⟩, ⟨145, false, (277889/1000000)⟩, ⟨123, true, (7124/15625)⟩, ⟨357, true, (242509/1000000)⟩, ⟨148, false, (662139/1000000)⟩, ⟨137, false, (169831/500000)⟩, ⟨126, true, (71013/200000)⟩, ⟨25, true, (83543/250000)⟩, ⟨13, true, (73033/250000)⟩, ⟨278, true, (364359/1000000)⟩, ⟨168, true, (48111/200000)⟩, ⟨68, true, (69401/500000)⟩, ⟨149, true, (152189/1000000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (57061/250000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13399110983/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 37, 39, 40, 42, 45, 47, 48, 49, 50, 51, 53, 55, 58, 59, 61, 64, 65, 68, 71, 72, 73, 75, 76, 78, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 8, [1, 76, 85, 78, 45], ⟨359, true, (226801/1000000)⟩⟩, ⟨.polynomial 71, [80, 77, 79, 13, 46], ⟨589, true, (163831/1000000)⟩⟩, ⟨.polynomial 12, [22, 77, 19, 79, 50], ⟨137, true, (84247/500000)⟩⟩, ⟨.polynomial 115, [90, 40, 87, 42, 47], ⟨136, true, (13861/100000)⟩⟩, ⟨.polynomial 121, [33, 93, 97, 35, 30], ⟨27, true, (154619/1000000)⟩⟩, ⟨.polynomial 106, [24, 80, 20, 82, 54], ⟨478, true, (218057/1000000)⟩⟩, ⟨.polynomial 15, [94, 21, 59, 89, 71], ⟨678, true, (39799/250000)⟩⟩, ⟨.polynomial 95, [28, 7, 25, 58, 12, 31, 79], ⟨249, true, (419851/1000000)⟩⟩]
def state100 : List Endpoint := [⟨249, true, (419851/1000000)⟩, ⟨678, true, (39799/250000)⟩, ⟨478, true, (218057/1000000)⟩, ⟨27, true, (154619/1000000)⟩, ⟨136, true, (13861/100000)⟩, ⟨137, true, (84247/500000)⟩, ⟨589, true, (163831/1000000)⟩, ⟨359, true, (226801/1000000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 96, [54, 101, 5, 59, 39, 16, 80], ⟨127, true, (83609/500000)⟩⟩, ⟨.polynomial 122, [84, 36, 24, 17, 26, 102, 78], ⟨137, true, (170761/1000000)⟩⟩, ⟨.polynomial 77, [25, 10, 24, 103, 91, 32, 82], ⟨789, true, (154779/1000000)⟩⟩, ⟨.polynomial 78, [87, 105, 67, 104, 89, 103, 56], ⟨79, true, (5659/50000)⟩⟩, ⟨.polynomial 19, [32, 100, 25, 16, 98, 62, 73], ⟨246, true, (57049/250000)⟩⟩, ⟨.polynomial 116, [36, 99, 68, 14, 35, 100, 86], ⟨568, true, (134689/1000000)⟩⟩, ⟨.polynomial 98, [68, 32, 24, 101, 25, 100, 77], ⟨689, true, (102801/500000)⟩⟩, ⟨.polynomial 107, [95, 96, 91, 34, 93, 5, 41], ⟨149, true, (78981/500000)⟩⟩]
def state101 : List Endpoint := [⟨149, true, (78981/500000)⟩, ⟨689, true, (102801/500000)⟩, ⟨568, true, (134689/1000000)⟩, ⟨246, true, (57049/250000)⟩, ⟨79, true, (5659/50000)⟩, ⟨789, true, (154779/1000000)⟩, ⟨137, true, (170761/1000000)⟩, ⟨127, true, (83609/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 80, [113, 58, 23, 110, 67, 35, 88], ⟨247, true, (231463/1000000)⟩⟩, ⟨.polynomial 108, [69, 52, 33, 110, 108, 64, 87], ⟨157, true, (106439/1000000)⟩⟩, ⟨.polynomial 126, [46, 93, 104, 110, 43, 95, 67], ⟨48, true, (276353/1000000)⟩⟩, ⟨.polynomial 25, [116, 5, 46, 107, 70, 102, 85], ⟨68, true, (141873/1000000)⟩⟩, ⟨.polynomial 27, [40, 108, 110, 103, 66, 23, 87], ⟨168, true, (244147/1000000)⟩⟩, ⟨.polynomial 28, [49, 96, 116, 36, 73, 15, 84], ⟨78, true, (60009/250000)⟩⟩, ⟨.polynomial 29, [43, 97, 112, 37, 68, 16, 85], ⟨278, true, (186343/500000)⟩⟩, ⟨.polynomial 99, [82, 119, 69], ⟨13, true, (9373/31250)⟩⟩]
def state102 : List Endpoint := [⟨13, true, (9373/31250)⟩, ⟨278, true, (186343/500000)⟩, ⟨78, true, (60009/250000)⟩, ⟨168, true, (244147/1000000)⟩, ⟨68, true, (141873/1000000)⟩, ⟨48, true, (276353/1000000)⟩, ⟨157, true, (106439/1000000)⟩, ⟨247, true, (231463/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨13, true, (9373/31250)⟩, ⟨278, true, (186343/500000)⟩, ⟨78, true, (60009/250000)⟩, ⟨168, true, (244147/1000000)⟩, ⟨68, true, (141873/1000000)⟩, ⟨48, true, (276353/1000000)⟩, ⟨157, true, (106439/1000000)⟩, ⟨247, true, (231463/1000000)⟩, ⟨149, true, (78981/500000)⟩, ⟨689, true, (102801/500000)⟩, ⟨246, true, (57049/250000)⟩, ⟨79, true, (5659/50000)⟩, ⟨789, true, (154779/1000000)⟩, ⟨137, true, (170761/1000000)⟩, ⟨127, true, (83609/500000)⟩, ⟨249, true, (419851/1000000)⟩, ⟨678, true, (39799/250000)⟩, ⟨478, true, (218057/1000000)⟩, ⟨27, true, (154619/1000000)⟩, ⟨136, true, (13861/100000)⟩, ⟨589, true, (163831/1000000)⟩, ⟨359, true, (226801/1000000)⟩, ⟨59, true, (73777/500000)⟩, ⟨489, true, (1469/8000)⟩, ⟨236, true, (142629/1000000)⟩, ⟨36, true, (35887/250000)⟩, ⟨24, true, (120339/500000)⟩, ⟨169, true, (341917/1000000)⟩, ⟨138, true, (117431/250000)⟩, ⟨349, true, (475249/1000000)⟩, ⟨347, true, (45167/100000)⟩, ⟨45, true, (316859/1000000)⟩, ⟨357, false, (6862/15625)⟩, ⟨35, true, (169959/250000)⟩, ⟨37, true, (344327/1000000)⟩, ⟨457, false, (234801/1000000)⟩, ⟨237, true, (385821/1000000)⟩, ⟨568, false, (15463/40000)⟩, ⟨456, false, (44877/125000)⟩, ⟨46, false, (28389/50000)⟩, ⟨156, false, (170081/250000)⟩, ⟨467, true, (26567/100000)⟩, ⟨146, true, (500753/1000000)⟩, ⟨67, true, (218889/1000000)⟩, ⟨46, true, (154329/500000)⟩, ⟨578, true, (199407/1000000)⟩, ⟨123, true, (7124/15625)⟩, ⟨56, false, (731437/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (57061/250000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 28, 30, 33, 35, 41, 42, 43, 48, 50, 51, 53, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 67, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.polynomial 123, [18, 81, 77], ⟨25, true, (340619/1000000)⟩⟩, ⟨.polynomial 100, [26, 45, 76], ⟨34, true, (272603/500000)⟩⟩, ⟨.polynomial 31, [27, 6, 74], ⟨38, true, (378421/1000000)⟩⟩, ⟨.polynomial 117, [37, 14, 73], ⟨39, true, (550507/1000000)⟩⟩, ⟨.polynomial 32, [85, 6, 49], ⟨58, true, (532443/1000000)⟩⟩, ⟨.polynomial 33, [29, 15, 80], ⟨234, true, (18553/40000)⟩⟩, ⟨.polynomial 124, [52, 56, 25], ⟨126, true, (183151/500000)⟩⟩, ⟨.polynomial 83, [31, 83, 79], ⟨238, true, (328629/1000000)⟩⟩]
def state103 : List Endpoint := [⟨238, true, (328629/1000000)⟩, ⟨126, true, (183151/500000)⟩, ⟨234, true, (18553/40000)⟩, ⟨58, true, (532443/1000000)⟩, ⟨39, true, (550507/1000000)⟩, ⟨38, true, (378421/1000000)⟩, ⟨34, true, (272603/500000)⟩, ⟨25, true, (340619/1000000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 118, [83, 27, 50], ⟨134, true, (732363/1000000)⟩⟩, ⟨.polynomial 34, [62, 39, 76], ⟨137, false, (13273/40000)⟩⟩, ⟨.polynomial 84, [63, 58, 38], ⟨148, false, (655771/1000000)⟩⟩, ⟨.polynomial 37, [30, 83, 14], ⟨138, true, (475757/1000000)⟩⟩, ⟨.polynomial 38, [85, 84, 28], ⟨378, true, (86299/250000)⟩⟩, ⟨.polynomial 39, [85, 84, 22], ⟨389, true, (195801/500000)⟩⟩, ⟨.polynomial 40, [81, 31, 79], ⟨148, true, (404057/1000000)⟩⟩, ⟨.polynomial 127, [55, 52, 18], ⟨158, false, (25711/31250)⟩⟩]
def state104 : List Endpoint := [⟨158, false, (25711/31250)⟩, ⟨148, true, (404057/1000000)⟩, ⟨389, true, (195801/500000)⟩, ⟨378, true, (86299/250000)⟩, ⟨138, true, (475757/1000000)⟩, ⟨148, false, (655771/1000000)⟩, ⟨137, false, (13273/40000)⟩, ⟨134, true, (732363/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 86, [3, 48], ⟨358, true, (39401/200000)⟩⟩, ⟨.polynomial 45, [47, 71], ⟨357, true, (246791/1000000)⟩⟩, ⟨.polynomial 109, [59, 56], ⟨567, true, (86217/500000)⟩⟩, ⟨.polynomial 47, [13], ⟨123, true, (18553/40000)⟩⟩, ⟨.polynomial 48, [11], ⟨145, false, (267637/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [83, 3, 102, 55, 17, 43], ⟨79, true, (116377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [84, 4, 103, 56, 85, 76], ⟨347, false, (602841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [85, 5, 104, 57, 84, 75], ⟨378, false, (463863/1000000)⟩⟩]
def state105 : List Endpoint := [⟨378, false, (463863/1000000)⟩, ⟨347, false, (602841/1000000)⟩, ⟨79, true, (116377/1000000)⟩, ⟨145, false, (267637/1000000)⟩, ⟨123, true, (18553/40000)⟩, ⟨567, true, (86217/500000)⟩, ⟨357, true, (246791/1000000)⟩, ⟨358, true, (39401/200000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,6, false⟩, [86, 6, 105, 58, 63, 99, 62], ⟨467, false, (415657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [85, 95, 3, 59, 20, 8, 45], ⟨578, true, (209273/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [73, 7, 69, 107, 105, 92, 53], ⟨179, true, (124649/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [85, 39, 5, 29, 58, 96, 95], ⟨457, true, (13253/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [83, 100, 104, 52, 54, 26, 33], ⟨46, true, (321329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [84, 101, 105, 53, 47, 63, 31], ⟨67, true, (226619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [85, 102, 106, 54, 108, 21, 15], ⟨146, true, (507381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [86, 103, 107, 55, 38, 61, 48], ⟨467, true, (136757/500000)⟩⟩]
def state106 : List Endpoint := [⟨467, true, (136757/500000)⟩, ⟨146, true, (507381/1000000)⟩, ⟨67, true, (226619/1000000)⟩, ⟨46, true, (321329/1000000)⟩, ⟨457, true, (13253/100000)⟩, ⟨179, true, (124649/1000000)⟩, ⟨578, true, (209273/1000000)⟩, ⟨467, false, (415657/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨467, true, (136757/500000)⟩, ⟨146, true, (507381/1000000)⟩, ⟨67, true, (226619/1000000)⟩, ⟨46, true, (321329/1000000)⟩, ⟨457, true, (13253/100000)⟩, ⟨179, true, (124649/1000000)⟩, ⟨578, true, (209273/1000000)⟩, ⟨467, false, (415657/1000000)⟩, ⟨378, false, (463863/1000000)⟩, ⟨347, false, (602841/1000000)⟩, ⟨145, false, (267637/1000000)⟩, ⟨123, true, (18553/40000)⟩, ⟨357, true, (246791/1000000)⟩, ⟨358, true, (39401/200000)⟩, ⟨158, false, (25711/31250)⟩, ⟨148, true, (404057/1000000)⟩, ⟨389, true, (195801/500000)⟩, ⟨378, true, (86299/250000)⟩, ⟨138, true, (475757/1000000)⟩, ⟨148, false, (655771/1000000)⟩, ⟨137, false, (13273/40000)⟩, ⟨134, true, (732363/1000000)⟩, ⟨238, true, (328629/1000000)⟩, ⟨126, true, (183151/500000)⟩, ⟨234, true, (18553/40000)⟩, ⟨38, true, (378421/1000000)⟩, ⟨25, true, (340619/1000000)⟩, ⟨13, true, (9373/31250)⟩, ⟨278, true, (186343/500000)⟩, ⟨78, true, (60009/250000)⟩, ⟨168, true, (244147/1000000)⟩, ⟨68, true, (141873/1000000)⟩, ⟨157, true, (106439/1000000)⟩, ⟨149, true, (78981/500000)⟩, ⟨246, true, (57049/250000)⟩, ⟨789, true, (154779/1000000)⟩, ⟨137, true, (170761/1000000)⟩, ⟨127, true, (83609/500000)⟩, ⟨249, true, (419851/1000000)⟩, ⟨359, true, (226801/1000000)⟩, ⟨59, true, (73777/500000)⟩, ⟨489, true, (1469/8000)⟩, ⟨236, true, (142629/1000000)⟩, ⟨349, true, (475249/1000000)⟩, ⟨347, true, (45167/100000)⟩, ⟨35, true, (169959/250000)⟩, ⟨37, true, (344327/1000000)⟩, ⟨457, false, (234801/1000000)⟩, ⟨237, true, (385821/1000000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 33, 34, 35, 36, 38, 40, 42, 44, 45, 46, 47, 53, 54, 55, 56, 61, 62, 65, 66, 67, 68, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [56, 71, 75, 42, 38, 43, 41], ⟨469, true, (30213/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [57, 72, 76, 43, 38, 37, 65], ⟨167, true, (1589/12500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [58, 73, 77, 44, 30, 19], ⟨678, true, (10073/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [57, 69, 39, 47, 76, 18], ⟨478, true, (54521/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 70, 40, 48, 43, 71, 69], ⟨579, true, (26799/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [14, 5, 77, 79, 26, 41], ⟨136, true, (34831/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [15, 6, 78, 80, 61, 53], ⟨456, false, (178543/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [15, 4, 78, 79, 53, 32], ⟨36, true, (144903/1000000)⟩⟩]
def state107 : List Endpoint := [⟨36, true, (144903/1000000)⟩, ⟨456, false, (178543/500000)⟩, ⟨136, true, (34831/250000)⟩, ⟨579, true, (26799/250000)⟩, ⟨478, true, (54521/250000)⟩, ⟨678, true, (10073/62500)⟩, ⟨167, true, (1589/12500)⟩, ⟨469, true, (30213/100000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [16, 5, 79, 80, 56, 30], ⟨236, true, (3581/25000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [28, 73, 5, 75, 33, 20, 31], ⟨237, true, (392763/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [29, 74, 6, 76, 31, 28], ⟨137, true, (42833/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [25, 75, 17, 43, 56, 38, 36], ⟨37, true, (353031/1000000)⟩⟩, ⟨.polynomial 87, [0, 91, 24], ⟨35, true, (346411/500000)⟩⟩, ⟨.polynomial 87, [75, 1, 92], ⟨357, false, (6726/15625)⟩⟩, ⟨.polynomial 88, [6, 45, 85], ⟨38, true, (5934/15625)⟩⟩, ⟨.polynomial 54, [95, 94, 19], ⟨45, true, (31853/100000)⟩⟩]
def state108 : List Endpoint := [⟨45, true, (31853/100000)⟩, ⟨38, true, (5934/15625)⟩, ⟨357, false, (6726/15625)⟩, ⟨35, true, (346411/500000)⟩, ⟨37, true, (353031/1000000)⟩, ⟨137, true, (42833/250000)⟩, ⟨237, true, (392763/1000000)⟩, ⟨236, true, (3581/25000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 55, [95, 45, 22], ⟨58, true, (542309/1000000)⟩⟩, ⟨.polynomial 89, [8, 51, 91], ⟨234, true, (116109/250000)⟩⟩, ⟨.polynomial 0, [9, 93, 89], ⟨238, true, (8231/25000)⟩⟩, ⟨.polynomial 112, [93, 13, 20], ⟨134, true, (147941/200000)⟩⟩, ⟨.polynomial 56, [94, 92, 20], ⟨347, true, (229757/500000)⟩⟩, ⟨.polynomial 91, [95, 91, 20], ⟨349, true, (48813/100000)⟩⟩, ⟨.polynomial 57, [16, 93, 52], ⟨138, true, (476471/1000000)⟩⟩, ⟨.polynomial 58, [12, 92, 28], ⟨139, true, (388981/1000000)⟩⟩]
def state109 : List Endpoint := [⟨139, true, (388981/1000000)⟩, ⟨138, true, (476471/1000000)⟩, ⟨349, true, (48813/100000)⟩, ⟨347, true, (229757/500000)⟩, ⟨134, true, (147941/200000)⟩, ⟨238, true, (8231/25000)⟩, ⟨234, true, (116109/250000)⟩, ⟨58, true, (542309/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 59, [96, 95, 21], ⟨378, true, (10849/31250)⟩⟩, ⟨.polynomial 61, [91, 21, 89], ⟨148, true, (101021/250000)⟩⟩, ⟨.polynomial 63, [24, 31, 89], ⟨169, true, (344769/1000000)⟩⟩, ⟨.polynomial 64, [91, 32, 62], ⟨189, true, (93107/250000)⟩⟩, ⟨.polynomial 105, [15, 105, 55, 68, 88], ⟨15, true, (25899/200000)⟩⟩, ⟨.polynomial 93, [17, 100, 14, 101, 37], ⟨36, true, (3673/25000)⟩⟩, ⟨.polynomial 67, [20, 101, 11, 102, 38], ⟨236, true, (72377/500000)⟩⟩, ⟨.polynomial 70, [15, 96, 2, 98, 41], ⟨59, true, (77841/500000)⟩⟩]
def state110 : List Endpoint := [⟨59, true, (77841/500000)⟩, ⟨236, true, (72377/500000)⟩, ⟨36, true, (3673/25000)⟩, ⟨15, true, (25899/200000)⟩, ⟨189, true, (93107/250000)⟩, ⟨169, true, (344769/1000000)⟩, ⟨148, true, (101021/250000)⟩, ⟨378, true, (10849/31250)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def kept111 : List Endpoint := [⟨59, true, (77841/500000)⟩, ⟨236, true, (72377/500000)⟩, ⟨36, true, (3673/25000)⟩, ⟨15, true, (25899/200000)⟩, ⟨189, true, (93107/250000)⟩, ⟨169, true, (344769/1000000)⟩, ⟨148, true, (101021/250000)⟩, ⟨378, true, (10849/31250)⟩, ⟨139, true, (388981/1000000)⟩, ⟨138, true, (476471/1000000)⟩, ⟨349, true, (48813/100000)⟩, ⟨347, true, (229757/500000)⟩, ⟨134, true, (147941/200000)⟩, ⟨238, true, (8231/25000)⟩, ⟨234, true, (116109/250000)⟩, ⟨58, true, (542309/1000000)⟩, ⟨357, false, (6726/15625)⟩, ⟨35, true, (346411/500000)⟩, ⟨37, true, (353031/1000000)⟩, ⟨237, true, (392763/1000000)⟩, ⟨456, false, (178543/500000)⟩, ⟨579, true, (26799/250000)⟩, ⟨167, true, (1589/12500)⟩, ⟨467, true, (136757/500000)⟩, ⟨146, true, (507381/1000000)⟩, ⟨67, true, (226619/1000000)⟩, ⟨46, true, (321329/1000000)⟩, ⟨457, true, (13253/100000)⟩, ⟨179, true, (124649/1000000)⟩, ⟨467, false, (415657/1000000)⟩, ⟨145, false, (267637/1000000)⟩, ⟨123, true, (18553/40000)⟩, ⟨357, true, (246791/1000000)⟩, ⟨358, true, (39401/200000)⟩, ⟨389, true, (195801/500000)⟩, ⟨148, false, (655771/1000000)⟩, ⟨137, false, (13273/40000)⟩, ⟨126, true, (183151/500000)⟩, ⟨25, true, (340619/1000000)⟩, ⟨13, true, (9373/31250)⟩, ⟨278, true, (186343/500000)⟩, ⟨168, true, (244147/1000000)⟩, ⟨68, true, (141873/1000000)⟩, ⟨149, true, (78981/500000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked111 : references state110 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 25, 27, 30, 32, 33, 34, 35, 36, 37, 39, 42, 43, 44, 45, 48, 51, 52, 55, 58, 59, 60, 62, 63, 65, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept111 := by decide +kernel

def steps111 : List Step := [⟨.polynomial 12, [12, 58, 9, 60, 35], ⟨137, true, (6899/40000)⟩⟩, ⟨.polynomial 115, [69, 23, 67, 25, 30], ⟨136, true, (35491/250000)⟩⟩, ⟨.polynomial 106, [13, 60, 9, 62, 38], ⟨478, true, (226087/1000000)⟩⟩, ⟨.polynomial 128, [18, 68, 45, 36, 59], ⟨568, true, (4359/31250)⟩⟩, ⟨.polynomial 15, [73, 11, 44, 69, 55], ⟨678, true, (161611/1000000)⟩⟩, ⟨.polynomial 96, [36, 78, 4, 43, 24, 8, 62], ⟨127, true, (174267/1000000)⟩⟩, ⟨.polynomial 122, [64, 23, 13, 9, 15, 79, 60], ⟨137, true, (87679/500000)⟩⟩, ⟨.polynomial 77, [14, 7, 41, 80, 70, 22, 64], ⟨789, true, (32151/200000)⟩⟩]
def state111 : List Endpoint := [⟨789, true, (32151/200000)⟩, ⟨137, true, (87679/500000)⟩, ⟨127, true, (174267/1000000)⟩, ⟨678, true, (161611/1000000)⟩, ⟨568, true, (4359/31250)⟩, ⟨478, true, (226087/1000000)⟩, ⟨136, true, (35491/250000)⟩, ⟨137, true, (6899/40000)⟩] ++ kept111
theorem checked111 : replayWithCorners facts clauses kept111 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 78, [67, 82, 51, 81, 69, 80, 38], ⟨79, true, (119521/1000000)⟩⟩, ⟨.polynomial 19, [21, 78, 15, 10, 76, 46, 56], ⟨246, true, (116921/500000)⟩⟩, ⟨.polynomial 98, [51, 20, 14, 78, 15, 77, 59], ⟨689, true, (106033/500000)⟩⟩, ⟨.polynomial 108, [50, 32, 19, 84, 82, 43, 66], ⟨157, true, (108751/1000000)⟩⟩, ⟨.polynomial 129, [26, 70, 79, 6, 25, 72, 48], ⟨248, true, (271283/1000000)⟩⟩, ⟨.polynomial 25, [90, 9, 30, 82, 51, 78, 65], ⟨68, true, (72433/500000)⟩⟩, ⟨.polynomial 29, [28, 72, 84, 21, 45, 11, 63], ⟨278, true, (76243/200000)⟩⟩, ⟨.polynomial 99, [61, 91, 46], ⟨13, true, (12313/40000)⟩⟩]
def state112 : List Endpoint := [⟨13, true, (12313/40000)⟩, ⟨278, true, (76243/200000)⟩, ⟨68, true, (72433/500000)⟩, ⟨248, true, (271283/1000000)⟩, ⟨157, true, (108751/1000000)⟩, ⟨689, true, (106033/500000)⟩, ⟨246, true, (116921/500000)⟩, ⟨79, true, (119521/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨13, true, (12313/40000)⟩, ⟨278, true, (76243/200000)⟩, ⟨68, true, (72433/500000)⟩, ⟨248, true, (271283/1000000)⟩, ⟨157, true, (108751/1000000)⟩, ⟨689, true, (106033/500000)⟩, ⟨246, true, (116921/500000)⟩, ⟨79, true, (119521/1000000)⟩, ⟨789, true, (32151/200000)⟩, ⟨137, true, (87679/500000)⟩, ⟨678, true, (161611/1000000)⟩, ⟨478, true, (226087/1000000)⟩, ⟨136, true, (35491/250000)⟩, ⟨236, true, (72377/500000)⟩, ⟨36, true, (3673/25000)⟩, ⟨169, true, (344769/1000000)⟩, ⟨138, true, (476471/1000000)⟩, ⟨349, true, (48813/100000)⟩, ⟨347, true, (229757/500000)⟩, ⟨134, true, (147941/200000)⟩, ⟨357, false, (6726/15625)⟩, ⟨37, true, (353031/1000000)⟩, ⟨237, true, (392763/1000000)⟩, ⟨456, false, (178543/500000)⟩, ⟨467, true, (136757/500000)⟩, ⟨146, true, (507381/1000000)⟩, ⟨67, true, (226619/1000000)⟩, ⟨46, true, (321329/1000000)⟩, ⟨457, true, (13253/100000)⟩, ⟨179, true, (124649/1000000)⟩, ⟨123, true, (18553/40000)⟩, ⟨56, false, (731437/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨358, false, (116477067/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11600889017/25000000000)⟩, ⟨238, false, (103975137/251000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (561942702219/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 18, 21, 25, 26, 27, 28, 32, 34, 35, 36, 39, 40, 41, 42, 43, 44, 47, 60, 61, 64, 65, 66, 67, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 91] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.polynomial 100, [14, 27, 50], ⟨34, true, (561249/1000000)⟩⟩, ⟨.polynomial 31, [15, 3, 48], ⟨38, true, (192393/500000)⟩⟩, ⟨.polynomial 117, [23, 9, 47], ⟨39, true, (35347/62500)⟩⟩, ⟨.polynomial 130, [40, 33, 22], ⟨124, true, (27177/50000)⟩⟩, ⟨.polynomial 33, [17, 10, 54], ⟨234, true, (117899/250000)⟩⟩, ⟨.polynomial 83, [18, 56, 52], ⟨238, true, (165377/500000)⟩⟩, ⟨.polynomial 83, [19, 42, 57], ⟨368, false, (17649/100000)⟩⟩, ⟨.polynomial 131, [25, 27, 35], ⟨345, true, (8079/50000)⟩⟩]
def state113 : List Endpoint := [⟨345, true, (8079/50000)⟩, ⟨368, false, (17649/100000)⟩, ⟨238, true, (165377/500000)⟩, ⟨234, true, (117899/250000)⟩, ⟨124, true, (27177/50000)⟩, ⟨39, true, (35347/62500)⟩, ⟨38, true, (192393/500000)⟩, ⟨34, true, (561249/1000000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 118, [58, 20, 33], ⟨134, true, (148469/200000)⟩⟩, ⟨.polynomial 84, [43, 41, 25], ⟨148, false, (10141/15625)⟩⟩, ⟨.polynomial 132, [19, 55, 39], ⟨139, true, (393007/1000000)⟩⟩, ⟨.polynomial 38, [59, 58, 21], ⟨378, true, (347611/1000000)⟩⟩, ⟨.polynomial 39, [59, 58, 17], ⟨389, true, (199033/500000)⟩⟩, ⟨.polynomial 40, [55, 24, 53], ⟨148, true, (412087/1000000)⟩⟩, ⟨.polynomial 133, [54, 43, 22], ⟨189, true, (94601/250000)⟩⟩, ⟨.polynomial 45, [33, 50], ⟨357, true, (251077/1000000)⟩⟩]
def state114 : List Endpoint := [⟨357, true, (251077/1000000)⟩, ⟨189, true, (94601/250000)⟩, ⟨148, true, (412087/1000000)⟩, ⟨389, true, (199033/500000)⟩, ⟨378, true, (347611/1000000)⟩, ⟨139, true, (393007/1000000)⟩, ⟨148, false, (10141/15625)⟩, ⟨134, true, (148469/200000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 109, [40, 39], ⟨567, true, (178041/1000000)⟩⟩, ⟨.polynomial 47, [12], ⟨123, true, (117899/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [57, 2, 71, 39, 56, 51], ⟨378, false, (46289/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [50, 2, 45, 72, 71, 60, 34], ⟨179, true, (125011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [56, 67, 71, 33, 16, 11, 6], ⟨146, true, (515743/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [57, 68, 72, 34, 22, 9], ⟨678, true, (1309/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, true⟩, [56, 1, 34, 72, 22, 76], ⟨16, true, (113159/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [57, 2, 35, 73, 72, 9], ⟨468, true, (49223/500000)⟩⟩]
def state115 : List Endpoint := [⟨468, true, (49223/500000)⟩, ⟨16, true, (113159/500000)⟩, ⟨678, true, (1309/8000)⟩, ⟨146, true, (515743/1000000)⟩, ⟨179, true, (125011/1000000)⟩, ⟨378, false, (46289/100000)⟩, ⟨123, true, (117899/250000)⟩, ⟨567, true, (178041/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def kept116 : List Endpoint := [⟨468, true, (49223/500000)⟩, ⟨16, true, (113159/500000)⟩, ⟨678, true, (1309/8000)⟩, ⟨146, true, (515743/1000000)⟩, ⟨179, true, (125011/1000000)⟩, ⟨378, false, (46289/100000)⟩, ⟨123, true, (117899/250000)⟩, ⟨189, true, (94601/250000)⟩, ⟨148, true, (412087/1000000)⟩, ⟨389, true, (199033/500000)⟩, ⟨378, true, (347611/1000000)⟩, ⟨139, true, (393007/1000000)⟩, ⟨148, false, (10141/15625)⟩, ⟨345, true, (8079/50000)⟩, ⟨368, false, (17649/100000)⟩, ⟨238, true, (165377/500000)⟩, ⟨234, true, (117899/250000)⟩, ⟨39, true, (35347/62500)⟩, ⟨38, true, (192393/500000)⟩, ⟨34, true, (561249/1000000)⟩, ⟨13, true, (12313/40000)⟩, ⟨68, true, (72433/500000)⟩, ⟨248, true, (271283/1000000)⟩, ⟨157, true, (108751/1000000)⟩, ⟨246, true, (116921/500000)⟩, ⟨789, true, (32151/200000)⟩, ⟨478, true, (226087/1000000)⟩, ⟨169, true, (344769/1000000)⟩, ⟨349, true, (48813/100000)⟩, ⟨237, true, (392763/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩]
theorem retainChecked116 : references state115 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 32, 35, 39, 41, 46, 64, 66, 67, 68, 69, 71, 72, 73, 75] = some kept116 := by decide +kernel

def steps116 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [5, 2, 35, 36, 29, 15], ⟨236, true, (145363/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [13, 31, 27, 32, 17, 7, 16], ⟨237, true, (399997/1000000)⟩⟩]
def state116 : List Endpoint := [⟨237, true, (399997/1000000)⟩, ⟨236, true, (145363/1000000)⟩] ++ kept116
theorem checked116 : replayWithCorners facts clauses kept116 steps116 = some state116 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-192393/500000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-561249/1000000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-35347/62500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-12313/40000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-165377/500000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-117899/250000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-117899/250000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-271283/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-199033/500000),[])]
def factor10 : Polynomial := [((41921/50000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor11 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-48813/100000),[])]
def factor12 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-393007/1000000),[])]
def factor13 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor14 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-412087/1000000),[])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-94601/250000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor17 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-145363/1000000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7]), ((17649/100000),[])]
def factor20 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-49223/500000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-344769/1000000),[])]
def factor22 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-113159/500000),[])]
def factor23 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-399997/1000000),[])]
def factor24 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-347611/1000000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-125011/1000000),[])]
def factor26 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-108751/1000000),[])]
def factor27 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-1309/8000),[])]
def factor28 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-32151/200000),[])]
def factor29 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-515743/1000000),[])]
def factor30 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-72433/500000),[])]
def factor32 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-116921/500000),[])]
def factor33 : Polynomial := [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state116, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (192393/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((192393/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (561249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((561249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (35347/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((35347/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (12313/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((12313/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (165377/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((165377/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (117899/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((117899/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (117899/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((117899/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (271283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((271283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (199033/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((199033/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (8079/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((8079/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (48813/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((48813/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (393007/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((393007/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (412087/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((412087/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (94601/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((94601/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (145363/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((145363/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, false, (17649/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,6,8)) ≤ (((17649/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (49223/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((49223/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (344769/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((344769/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (113159/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((113159/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (399997/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((399997/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (347611/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((347611/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (125011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((125011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (108751/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((108751/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (1309/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((1309/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (32151/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((32151/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (515743/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((515743/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (72433/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((72433/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (116921/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((116921/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(58059/125000)), ((31/251),(222857/1000000)), ((724731/1000000),(393651/500000)), ((850531/1000000),(220/251)), ((535983/1000000),(796119/1000000)), ((626299/1000000),(745061/1000000)), ((90293/125000),(774847/1000000)), ((218987/1000000),(247833/1000000)), ((158047/500000),(197451/500000)), ((322717/500000),(716403/1000000)), ((484393/500000),1), ((87851/200000),(58051/125000)), ((9979/62500),(145223/500000)), ((229643/250000),1)]

def box0 : Box := [((31/251),(262647/500000)), ((31/251),(275269/1000000)), ((724731/1000000),(220/251)), ((626299/1000000),(220/251)), ((535983/1000000),(220/251)), ((535983/1000000),(220/251)), ((26197/62500),(420089/500000)), ((31/251),(495221/1000000)), ((31/251),(307631/500000)), ((389273/1000000),(156699/200000)), ((89269/125000),1), ((87851/200000),(550133/1000000)), ((31/251),(31657/55000)), ((89269/125000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(219581/1000000)⟩, ⟨1,3,true,(274419/500000)⟩, ⟨2,2,true,(551949/1000000)⟩, ⟨3,0,false,(262647/500000)⟩, ⟨4,1,false,(275269/1000000)⟩, ⟨4,2,true,(724731/1000000)⟩, ⟨4,11,true,(87851/200000)⟩, ⟨5,3,true,(626299/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(262647/500000)), ((31/251),(275269/1000000)), ((724731/1000000),(393651/500000)), ((388553/500000),(220/251)), ((535983/1000000),(220/251)), ((626299/1000000),(220/251)), ((26197/62500),(420089/500000)), ((31/251),(495221/1000000)), ((31/251),(307631/500000)), ((389273/1000000),(156699/200000)), ((484393/500000),1), ((87851/200000),(538643/1000000)), ((31/251),(496757/1000000)), ((89269/125000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(626299/1000000)⟩, ⟨7,3,true,(187191/250000)⟩, ⟨7,10,true,(87227/100000)⟩, ⟨8,2,false,(393651/500000)⟩, ⟨8,3,true,(388553/500000)⟩, ⟨8,10,true,(484393/500000)⟩, ⟨8,11,false,(538643/1000000)⟩, ⟨9,12,false,(496757/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(262647/500000)), ((31/251),(275269/1000000)), ((724731/1000000),(393651/500000)), ((850531/1000000),(220/251)), ((535983/1000000),(796119/1000000)), ((626299/1000000),(791181/1000000)), ((26197/62500),(420089/500000)), ((31/251),(495221/1000000)), ((31/251),(307631/500000)), ((389273/1000000),(156699/200000)), ((484393/500000),1), ((87851/200000),(58051/125000)), ((78869/500000),(120469/250000)), ((185537/250000),1)]
def cutGroup2 : List Cut := [⟨10,4,false,(871029/1000000)⟩, ⟨11,12,false,(120469/250000)⟩, ⟨12,12,true,(78869/500000)⟩, ⟨12,13,true,(185537/250000)⟩, ⟨13,4,false,(796119/1000000)⟩, ⟨14,3,true,(850531/1000000)⟩, ⟨14,11,false,(58051/125000)⟩, ⟨15,5,false,(791181/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(262647/500000)), ((31/251),(275269/1000000)), ((724731/1000000),(393651/500000)), ((850531/1000000),(220/251)), ((535983/1000000),(796119/1000000)), ((626299/1000000),(94569/125000)), ((60601/100000),(774847/1000000)), ((218987/1000000),(495221/1000000)), ((31/251),(307631/500000)), ((389273/1000000),(156699/200000)), ((484393/500000),1), ((87851/200000),(58051/125000)), ((78869/500000),(145223/500000)), ((91457/100000),1)]
def cutGroup3 : List Cut := [⟨15,13,true,(91457/100000)⟩, ⟨16,12,false,(145223/500000)⟩, ⟨17,7,true,(218987/1000000)⟩, ⟨18,6,false,(823351/1000000)⟩, ⟨19,6,true,(6947/15625)⟩, ⟨20,6,false,(774847/1000000)⟩, ⟨21,5,false,(94569/125000)⟩, ⟨21,6,true,(60601/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(58059/125000)), ((31/251),(275269/1000000)), ((724731/1000000),(393651/500000)), ((850531/1000000),(220/251)), ((535983/1000000),(796119/1000000)), ((626299/1000000),(94569/125000)), ((60601/100000),(774847/1000000)), ((218987/1000000),(392387/1000000)), ((158047/500000),(44063/100000)), ((60259/100000),(754693/1000000)), ((484393/500000),1), ((87851/200000),(58051/125000)), ((78869/500000),(145223/500000)), ((229643/250000),1)]
def cutGroup4 : List Cut := [⟨21,7,false,(21811/50000)⟩, ⟨21,13,true,(229643/250000)⟩, ⟨22,0,false,(58059/125000)⟩, ⟨23,9,true,(60259/100000)⟩, ⟨24,8,false,(44063/100000)⟩, ⟨25,8,true,(158047/500000)⟩, ⟨26,9,false,(754693/1000000)⟩, ⟨27,7,false,(392387/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(58059/125000)), ((31/251),(222857/1000000)), ((724731/1000000),(393651/500000)), ((850531/1000000),(220/251)), ((535983/1000000),(796119/1000000)), ((626299/1000000),(94569/125000)), ((90293/125000),(774847/1000000)), ((218987/1000000),(247833/1000000)), ((158047/500000),(44063/100000)), ((60259/100000),(716403/1000000)), ((484393/500000),1), ((87851/200000),(58051/125000)), ((78869/500000),(145223/500000)), ((229643/250000),1)]
def cutGroup5 : List Cut := [⟨28,9,false,(754083/1000000)⟩, ⟨29,7,false,(166873/500000)⟩, ⟨30,9,false,(716403/1000000)⟩, ⟨31,7,false,(19973/62500)⟩, ⟨32,6,true,(121857/200000)⟩, ⟨33,1,false,(222857/1000000)⟩, ⟨33,6,true,(90293/125000)⟩, ⟨33,7,false,(247833/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨34,8,false,(197451/500000)⟩, ⟨34,12,true,(9979/62500)⟩, ⟨35,5,false,(745061/1000000)⟩, ⟨35,9,true,(322717/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state116, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state116, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor36.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor36 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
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
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hkept111 := retain_endpoints hstate110 retainChecked111
  have hstate111 := replayWithCorners_sound hs hx hr hkept111 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hkept116 := retain_endpoints hstate115 retainChecked116
  have hstate116 := replayWithCorners_sound hs hx hr hkept116 checked116
  exact coordinate_false p hbox hs hstate116


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRppmmmppmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmppmpp
