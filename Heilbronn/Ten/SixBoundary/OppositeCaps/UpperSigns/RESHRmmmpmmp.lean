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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESHBoundsRmmmpm

/-! The scalar contradiction of the RE/SH route Rmmmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmmp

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,5) true, Bracket.fact (7,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (3,7,9) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-410575635401/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((548206071111/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((21215557/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((52556563267/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((126570042169/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb19 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (5,7,3) true) :: (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht13 (by rfl)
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
  have hf21 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb22 := (Bracket.fact (0,4,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht22 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht22 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht22 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb23 := (Bracket.fact (9,3,6) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (43577514977/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43577514977/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((44601930313/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,5,8,9⟩
def clause : Clause := [[(1,[25, 89]), (-1,[28, 59]), (-1,[29, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,7⟩
def clause : Clause := [[(-1,[12, 147]), (1,[14, 127]), (-1,[17, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,5,8⟩
def clause : Clause := [[(-1,[123, 158]), (-1,[125, 138]), (1,[128, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 2 4 5 1 7
def clause : Clause := [[(1,[145, 27]), (-1,[157, 24]), (-1,[147, 25]), (-1,[457, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (-1,[689, 35]), (-1,[389, 56]), (1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(-1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 7 3 5 1 8
def clause : Clause := [[(1,[135, 278]), (-1,[158, 237]), (-1,[138, 257]), (-1,[358, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 7 5 1 8 9
def clause : Clause := [[(-1,[158, 279]), (1,[189, 257]), (-1,[589, 127]), (-1,[159, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (-1,[69, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 2 1 8 9
def clause : Clause := [[(-1,[128, 359]), (-1,[189, 235]), (1,[289, 135]), (-1,[129, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(-1,[146, 359]), (-1,[169, 345]), (1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 1 6 8 9
def clause : Clause := [[(1,[168, 359]), (-1,[689, 135]), (-1,[189, 356]), (-1,[169, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [[(-1,[156, 379]), (-1,[167, 359]), (1,[567, 139]), (-1,[157, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (-1,[578, 14]), (1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 0 5 1 8
def clause : Clause := [[(-1,[15, 678]), (1,[158, 67]), (-1,[18, 567]), (-1,[58, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(-1,[235, 168]), (1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(-1,[135, 689]), (1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 0 2 5 8
def clause : Clause := [[(1,[25, 789]), (-1,[258, 79]), (-1,[58, 279]), (-1,[28, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (-1,[46, 289]), (1,[26, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 8 9 3 5 1 6
def clause : Clause := [[(-1,[135, 689]), (-1,[156, 389]), (1,[136, 589]), (-1,[356, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (-1,[157, 489]), (-1,[147, 589]), (1,[457, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 8 9 5 1 6 7
def clause : Clause := [[(-1,[156, 789]), (-1,[167, 589]), (1,[567, 189]), (-1,[157, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,8,9) 6
def clause : Clause := [[(1,[589]), (-1,[568]), (-1,[689]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(1,[14, 178]), (-1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (-1,[17, 578]), (1,[78, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(-1,[138, 689]), (-1,[368, 189]), (1,[389, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 7 5 1 8 9
def clause : Clause := [[(1,[158, 79]), (-1,[189, 57]), (-1,[589, 17]), (-1,[159, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (1,[68, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 5 1 6 7 8
def clause : Clause := [[(-1,[167, 358]), (-1,[678, 135]), (-1,[178, 356]), (1,[168, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 6 4 5 7 8
def clause : Clause := [[(-1,[457, 368]), (1,[578, 346]), (-1,[478, 356]), (-1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(-1,[356, 148]), (1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 5 8 0 4 1 6
def clause : Clause := [[(-1,[14, 568]), (1,[146, 58]), (-1,[16, 458]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 7 8 3 5 1 6
def clause : Clause := [[(-1,[135, 678]), (-1,[156, 378]), (1,[136, 578]), (-1,[356, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    signed_clause hs C64.terms (by simpa [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C65.terms (by
      have h := p.upper_area.1
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.2
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 57, 23], ⟨127, false, (194791/500000)⟩⟩, ⟨.polynomial 1, [3, 34, 30], ⟨168, false, (46733/100000)⟩⟩, ⟨.polynomial 2, [4, 34, 30], ⟨178, false, (46733/100000)⟩⟩, ⟨.polynomial 3, [90, 82, 87, 85, 22], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [91, 80, 89, 85, 20], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [89, 81, 0, 84, 24], ⟨18, true, (107453/1000000)⟩⟩, ⟨.polynomial 6, [1, 81, 89, 82, 25], ⟨89, true, (73633/250000)⟩⟩, ⟨.polynomial 7, [94, 66, 90, 76, 26], ⟨239, true, (125347/1000000)⟩⟩]
def state0 : List Endpoint := [⟨239, true, (125347/1000000)⟩, ⟨89, true, (73633/250000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨178, false, (46733/100000)⟩, ⟨168, false, (46733/100000)⟩, ⟨127, false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 59, 4, 77, 24], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 9, [96, 57, 91, 76, 21], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 10, [1, 58, 77, 61, 22], ⟨138, true, (98979/1000000)⟩⟩, ⟨.polynomial 11, [90, 60, 88, 62, 27], ⟨157, true, (103239/1000000)⟩⟩, ⟨.polynomial 12, [90, 60, 88, 62, 28], ⟨568, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [92, 39, 89, 43, 15], ⟨59, true, (107811/1000000)⟩⟩, ⟨.polynomial 14, [98, 54, 87, 79, 13], ⟨14, true, (30879/250000)⟩⟩, ⟨.polynomial 15, [9, 45, 87, 46, 15], ⟨15, true, (108021/1000000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (108021/1000000)⟩, ⟨14, true, (30879/250000)⟩, ⟨59, true, (107811/1000000)⟩, ⟨568, true, (103239/1000000)⟩, ⟨157, true, (103239/1000000)⟩, ⟨138, true, (98979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [7, 47, 78, 5, 24], ⟨128, true, (23309/200000)⟩⟩, ⟨.polynomial 17, [0, 47, 75, 48, 17], ⟨125, true, (11853/40000)⟩⟩, ⟨.polynomial 18, [51, 38, 5, 42, 16], ⟨569, true, (29289/250000)⟩⟩, ⟨.polynomial 19, [59, 47, 54, 7, 16], ⟨457, true, (29289/250000)⟩⟩, ⟨.polynomial 20, [72, 51, 9, 62, 24], ⟨358, true, (97939/1000000)⟩⟩, ⟨.polynomial 21, [9, 107, 61, 106, 1, 105, 26], ⟨27, true, (114051/1000000)⟩⟩, ⟨.polynomial 22, [4, 12, 53, 109, 82, 18, 38], ⟨128, true, (70131/500000)⟩⟩, ⟨.polynomial 23, [91, 9, 80, 105, 15, 100, 42], ⟨379, true, (31241/250000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (31241/250000)⟩, ⟨128, true, (70131/500000)⟩, ⟨27, true, (114051/1000000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨457, true, (29289/250000)⟩, ⟨569, true, (29289/250000)⟩, ⟨125, true, (11853/40000)⟩, ⟨128, true, (23309/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [89, 101, 64, 109, 87, 8, 38], ⟨127, true, (69243/500000)⟩⟩, ⟨.polynomial 25, [80, 102, 65, 107, 78, 9, 39], ⟨137, true, (194421/1000000)⟩⟩, ⟨.polynomial 26, [72, 12, 46, 108, 71, 104, 39], ⟨369, true, (57339/500000)⟩⟩, ⟨.polynomial 27, [67, 103, 62, 11, 66, 104, 41], ⟨178, true, (174821/1000000)⟩⟩, ⟨.polynomial 28, [16, 95, 0, 97, 56, 19, 30], ⟨237, true, (26313/250000)⟩⟩, ⟨.polynomial 29, [111, 86, 76, 7, 15, 0, 44], ⟨257, true, (16041/125000)⟩⟩, ⟨.polynomial 30, [61, 1, 19, 0, 9, 5, 38], ⟨278, true, (113303/1000000)⟩⟩, ⟨.polynomial 31, [62, 88, 57, 6, 61, 0, 31], ⟨257, true, (82403/500000)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (82403/500000)⟩, ⟨278, true, (113303/1000000)⟩, ⟨257, true, (16041/125000)⟩, ⟨237, true, (26313/250000)⟩, ⟨178, true, (174821/1000000)⟩, ⟨369, true, (57339/500000)⟩, ⟨137, true, (194421/1000000)⟩, ⟨127, true, (69243/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [17, 82, 106, 88, 112, 83, 48], ⟨146, true, (49923/500000)⟩⟩, ⟨.polynomial 33, [53, 115, 26, 83, 104, 12, 40], ⟨68, true, (7919/50000)⟩⟩, ⟨.polynomial 34, [11, 81, 56, 103, 92, 13, 42], ⟨289, true, (20579/125000)⟩⟩, ⟨.polynomial 35, [2, 82, 59, 91, 73, 85, 43], ⟨469, true, (100699/1000000)⟩⟩, ⟨.polynomial 36, [56, 87, 58, 86, 60, 15, 43], ⟨168, true, (156461/1000000)⟩⟩, ⟨.polynomial 37, [70, 13, 62, 84, 25, 10, 43], ⟨567, true, (105291/1000000)⟩⟩, ⟨.polynomial 38, [123, 78, 6, 23, 115, 103, 43], ⟨27, true, (149021/1000000)⟩⟩, ⟨.polynomial 39, [121, 79, 88, 24, 116, 94, 44], ⟨37, true, (12029/50000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (12029/50000)⟩, ⟨27, true, (149021/1000000)⟩, ⟨567, true, (105291/1000000)⟩, ⟨168, true, (156461/1000000)⟩, ⟨469, true, (100699/1000000)⟩, ⟨289, true, (20579/125000)⟩, ⟨68, true, (7919/50000)⟩, ⟨146, true, (49923/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, true, (12029/50000)⟩, ⟨27, true, (149021/1000000)⟩, ⟨567, true, (105291/1000000)⟩, ⟨168, true, (156461/1000000)⟩, ⟨469, true, (100699/1000000)⟩, ⟨289, true, (20579/125000)⟩, ⟨68, true, (7919/50000)⟩, ⟨146, true, (49923/500000)⟩, ⟨257, true, (82403/500000)⟩, ⟨137, true, (194421/1000000)⟩, ⟨127, true, (69243/500000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨569, true, (29289/250000)⟩, ⟨125, true, (11853/40000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨14, true, (30879/250000)⟩, ⟨59, true, (107811/1000000)⟩, ⟨568, true, (103239/1000000)⟩, ⟨157, true, (103239/1000000)⟩, ⟨138, true, (98979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨89, true, (73633/250000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 40, 41, 42, 43, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 90, 91, 92, 94, 95, 96, 97, 100, 101, 103, 104, 105, 106, 107, 109, 110, 112, 113, 116, 117, 118, 120, 122, 124, 126, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [85, 58, 50, 15, 84, 59, 29], ⟨78, true, (54271/250000)⟩⟩, ⟨.polynomial 41, [89, 4, 67, 24, 87, 20, 28], ⟨36, true, (174177/1000000)⟩⟩, ⟨.polynomial 42, [16, 45, 25, 4, 86, 49, 29], ⟨67, true, (20469/200000)⟩⟩, ⟨.polynomial 43, [83, 6, 16, 68, 24, 20, 34], ⟨268, true, (18779/200000)⟩⟩, ⟨.polynomial 44, [71, 46, 23, 16, 15, 50, 31], ⟨369, true, (30817/250000)⟩⟩, ⟨.polynomial 45, [96, 54, 85, 86, 93, 77, 46], ⟨379, true, (71839/500000)⟩⟩, ⟨.polynomial 46, [79, 87, 90, 78, 30, 55, 47], ⟨789, true, (72529/500000)⟩⟩, ⟨.polynomial 47, [97, 49, 83, 29, 94, 12, 35], ⟨26, true, (12121/125000)⟩⟩]
def state5 : List Endpoint := [⟨26, true, (12121/125000)⟩, ⟨789, true, (72529/500000)⟩, ⟨379, true, (71839/500000)⟩, ⟨369, true, (30817/250000)⟩, ⟨268, true, (18779/200000)⟩, ⟨67, true, (20469/200000)⟩, ⟨36, true, (174177/1000000)⟩, ⟨78, true, (54271/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [75, 50, 61, 72, 74, 52, 34], ⟨136, true, (84167/500000)⟩⟩, ⟨.polynomial 49, [72, 2, 27, 63, 68, 57, 34], ⟨457, true, (69001/500000)⟩⟩, ⟨.polynomial 50, [63, 3, 57, 58, 28, 52, 35], ⟨567, true, (110173/1000000)⟩⟩, ⟨.polynomial 51, [3, 98, 87], ⟨24, true, (35371/125000)⟩⟩, ⟨.polynomial 52, [13, 97, 20], ⟨25, true, (406827/1000000)⟩⟩, ⟨.polynomial 53, [11, 100, 82], ⟨34, true, (360177/1000000)⟩⟩, ⟨.polynomial 54, [52, 14, 99], ⟨357, false, (108583/200000)⟩⟩, ⟨.polynomial 55, [102, 21, 71], ⟨48, true, (17219/50000)⟩⟩]
def state6 : List Endpoint := [⟨48, true, (17219/50000)⟩, ⟨357, false, (108583/200000)⟩, ⟨34, true, (360177/1000000)⟩, ⟨25, true, (406827/1000000)⟩, ⟨24, true, (35371/125000)⟩, ⟨567, true, (110173/1000000)⟩, ⟨457, true, (69001/500000)⟩, ⟨136, true, (84167/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [101, 13, 5], ⟨56, true, (152759/500000)⟩⟩, ⟨.polynomial 57, [91, 13, 34], ⟨258, true, (145067/500000)⟩⟩, ⟨.polynomial 58, [84, 13, 30], ⟨359, true, (20839/62500)⟩⟩, ⟨.polynomial 59, [28, 13, 64], ⟨139, true, (431099/1000000)⟩⟩, ⟨.polynomial 60, [10, 79, 38], ⟨145, true, (334241/1000000)⟩⟩, ⟨.polynomial 61, [28, 77, 24], ⟨148, true, (349307/1000000)⟩⟩, ⟨.polynomial 62, [40, 11, 69], ⟨156, true, (76603/250000)⟩⟩, ⟨.polynomial 63, [40, 35, 65], ⟨589, true, (62679/200000)⟩⟩]
def state7 : List Endpoint := [⟨589, true, (62679/200000)⟩, ⟨156, true, (76603/250000)⟩, ⟨148, true, (349307/1000000)⟩, ⟨145, true, (334241/1000000)⟩, ⟨139, true, (431099/1000000)⟩, ⟨359, true, (20839/62500)⟩, ⟨258, true, (145067/500000)⟩, ⟨56, true, (152759/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [38], ⟨13, true, (108021/1000000)⟩⟩, ⟨.polynomial 65, [4], ⟨134, false, (665759/1000000)⟩⟩, ⟨.polynomial 66, [93], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [67, 99, 108, 28, 115, 107, 8], ⟨357, true, (22509/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [68, 100, 109, 29, 112, 10, 4], ⟨578, true, (361411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [68, 98, 116, 27, 112, 38, 88], ⟨167, true, (104237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [68, 96, 13, 28, 114, 41], ⟨568, true, (53887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, false⟩, [69, 97, 14, 29, 47, 12], ⟨569, true, (6383/50000)⟩⟩]
def state8 : List Endpoint := [⟨569, true, (6383/50000)⟩, ⟨568, true, (53887/500000)⟩, ⟨167, true, (104237/1000000)⟩, ⟨578, true, (361411/1000000)⟩, ⟨357, true, (22509/62500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (665759/1000000)⟩, ⟨13, true, (108021/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨569, true, (6383/50000)⟩, ⟨568, true, (53887/500000)⟩, ⟨167, true, (104237/1000000)⟩, ⟨578, true, (361411/1000000)⟩, ⟨357, true, (22509/62500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (665759/1000000)⟩, ⟨13, true, (108021/1000000)⟩, ⟨156, true, (76603/250000)⟩, ⟨148, true, (349307/1000000)⟩, ⟨145, true, (334241/1000000)⟩, ⟨139, true, (431099/1000000)⟩, ⟨359, true, (20839/62500)⟩, ⟨56, true, (152759/500000)⟩, ⟨48, true, (17219/50000)⟩, ⟨357, false, (108583/200000)⟩, ⟨34, true, (360177/1000000)⟩, ⟨25, true, (406827/1000000)⟩, ⟨24, true, (35371/125000)⟩, ⟨136, true, (84167/500000)⟩, ⟨789, true, (72529/500000)⟩, ⟨379, true, (71839/500000)⟩, ⟨369, true, (30817/250000)⟩, ⟨78, true, (54271/250000)⟩, ⟨37, true, (12029/50000)⟩, ⟨168, true, (156461/1000000)⟩, ⟨469, true, (100699/1000000)⟩, ⟨68, true, (7919/50000)⟩, ⟨146, true, (49923/500000)⟩, ⟨257, true, (82403/500000)⟩, ⟨137, true, (194421/1000000)⟩, ⟨127, true, (69243/500000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨14, true, (30879/250000)⟩, ⟨138, true, (98979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 25, 26, 27, 31, 32, 35, 36, 38, 39, 40, 41, 42, 43, 46, 47, 51, 52, 53, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 81, 83, 84, 87, 89, 91, 92, 93, 94, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 119, 120, 121, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [51, 4, 82, 24, 36, 49], ⟨78, false, (413037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [52, 5, 83, 25, 53, 6], ⟨347, false, (120777/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [53, 6, 84, 26, 40, 37, 43], ⟨178, false, (175373/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 7, 85, 27, 82, 14, 60], ⟨179, true, (128873/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 5, 31, 17, 90, 82, 81], ⟨236, true, (126609/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [54, 8, 28, 87, 91, 83, 82], ⟨237, true, (139067/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [55, 9, 29, 88, 39, 64], ⟨157, true, (118177/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [55, 72, 79, 2, 78, 28, 63], ⟨679, true, (99259/1000000)⟩⟩]
def state9 : List Endpoint := [⟨679, true, (99259/1000000)⟩, ⟨157, true, (118177/1000000)⟩, ⟨237, true, (139067/1000000)⟩, ⟨236, true, (126609/1000000)⟩, ⟨179, true, (128873/1000000)⟩, ⟨178, false, (175373/500000)⟩, ⟨347, false, (120777/200000)⟩, ⟨78, false, (413037/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [55, 72, 80, 82, 85, 75, 40], ⟨368, true, (18733/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [55, 5, 80, 40, 4, 28, 31], ⟨367, true, (131297/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [56, 6, 81, 41, 86, 20, 72], ⟨457, true, (21703/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [57, 7, 82, 42, 83, 19, 11], ⟨567, true, (135821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 72, 2, 80, 19, 46, 92], ⟨16, true, (25487/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [11, 73, 3, 81, 25, 75, 69], ⟨569, true, (5201/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [59, 40, 36, 82, 8, 87, 85], ⟨267, true, (125843/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [59, 23, 34, 80, 47, 73], ⟨568, true, (53937/500000)⟩⟩]
def state10 : List Endpoint := [⟨568, true, (53937/500000)⟩, ⟨267, true, (125843/1000000)⟩, ⟨569, true, (5201/40000)⟩, ⟨16, true, (25487/250000)⟩, ⟨567, true, (135821/1000000)⟩, ⟨457, true, (21703/125000)⟩, ⟨367, true, (131297/1000000)⟩, ⟨368, true, (18733/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [60, 9, 46, 20, 60], ⟨157, false, (32193/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [32, 5, 7, 82, 84, 80, 76], ⟨468, true, (124861/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [33, 6, 8, 83, 62, 1], ⟨156, false, (56953/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [62, 15, 40, 49, 10, 44, 74], ⟨678, true, (53169/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [62, 13, 81, 9, 38, 37, 105], ⟨27, true, (18271/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [63, 14, 82, 10, 37, 105, 28], ⟨37, true, (31809/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 15, 83, 11, 105, 35, 9], ⟨67, true, (32509/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [65, 16, 84, 12, 37, 104, 61], ⟨78, true, (250869/1000000)⟩⟩]
def state11 : List Endpoint := [⟨78, true, (250869/1000000)⟩, ⟨67, true, (32509/250000)⟩, ⟨37, true, (31809/125000)⟩, ⟨27, true, (18271/100000)⟩, ⟨678, true, (53169/500000)⟩, ⟨156, false, (56953/100000)⟩, ⟨468, true, (124861/1000000)⟩, ⟨157, false, (32193/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨78, true, (250869/1000000)⟩, ⟨67, true, (32509/250000)⟩, ⟨37, true, (31809/125000)⟩, ⟨27, true, (18271/100000)⟩, ⟨678, true, (53169/500000)⟩, ⟨156, false, (56953/100000)⟩, ⟨468, true, (124861/1000000)⟩, ⟨568, true, (53937/500000)⟩, ⟨267, true, (125843/1000000)⟩, ⟨569, true, (5201/40000)⟩, ⟨16, true, (25487/250000)⟩, ⟨567, true, (135821/1000000)⟩, ⟨457, true, (21703/125000)⟩, ⟨368, true, (18733/200000)⟩, ⟨679, true, (99259/1000000)⟩, ⟨157, true, (118177/1000000)⟩, ⟨236, true, (126609/1000000)⟩, ⟨179, true, (128873/1000000)⟩, ⟨178, false, (175373/500000)⟩, ⟨78, false, (413037/1000000)⟩, ⟨167, true, (104237/1000000)⟩, ⟨578, true, (361411/1000000)⟩, ⟨357, true, (22509/62500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (665759/1000000)⟩, ⟨148, true, (349307/1000000)⟩, ⟨789, true, (72529/500000)⟩, ⟨379, true, (71839/500000)⟩, ⟨369, true, (30817/250000)⟩, ⟨146, true, (49923/500000)⟩, ⟨257, true, (82403/500000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨138, true, (98979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 26, 27, 28, 29, 30, 33, 44, 45, 46, 52, 53, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 77, 78, 79, 81, 82, 84, 85, 87, 89, 90, 91, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 106, 107, 109, 110] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [39, 15, 52, 12, 23, 24], ⟨347, false, (470939/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [40, 16, 53, 13, 58, 56], ⟨137, true, (199273/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [41, 17, 54, 14, 41], ⟨457, false, (72881/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [42, 18, 55, 15, 56, 41], ⟨578, false, (512291/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [43, 19, 56, 16, 29, 54], ⟨178, true, (45963/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [10, 25, 16, 20, 69, 40, 21], ⟨237, true, (142793/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [11, 26, 17, 21, 37, 39, 19], ⟨378, true, (47857/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [3, 11, 14, 18, 71, 1, 70], ⟨236, true, (142093/1000000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (142093/1000000)⟩, ⟨378, true, (47857/500000)⟩, ⟨237, true, (142793/1000000)⟩, ⟨178, true, (45963/250000)⟩, ⟨578, false, (512291/1000000)⟩, ⟨457, false, (72881/200000)⟩, ⟨137, true, (199273/1000000)⟩, ⟨347, false, (470939/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [4, 12, 15, 19, 58, 3], ⟨168, true, (182769/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 3,7, true⟩, [46, 57, 18, 16, 31, 2, 36], ⟨367, true, (138747/1000000)⟩⟩, ⟨.polynomial 67, [13, 77, 40], ⟨25, true, (110129/250000)⟩⟩, ⟨.polynomial 68, [13, 78, 33], ⟨35, true, (22113/31250)⟩⟩, ⟨.polynomial 68, [57, 14, 79], ⟨357, false, (529023/1000000)⟩⟩, ⟨.polynomial 69, [80, 14, 24], ⟨56, true, (358857/1000000)⟩⟩, ⟨.polynomial 70, [81, 14, 35], ⟨58, true, (2204/3125)⟩⟩, ⟨.polynomial 71, [7, 75, 69], ⟨235, true, (328093/1000000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (328093/1000000)⟩, ⟨58, true, (2204/3125)⟩, ⟨56, true, (358857/1000000)⟩, ⟨357, false, (529023/1000000)⟩, ⟨35, true, (22113/31250)⟩, ⟨25, true, (110129/250000)⟩, ⟨367, true, (138747/1000000)⟩, ⟨168, true, (182769/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [77, 24, 67], ⟨247, true, (311843/1000000)⟩⟩, ⟨.polynomial 73, [71, 7, 28], ⟨357, true, (22973/62500)⟩⟩, ⟨.polynomial 74, [72, 46, 27], ⟨359, true, (346293/1000000)⟩⟩, ⟨.polynomial 75, [17, 46, 36], ⟨139, true, (29489/62500)⟩⟩, ⟨.polynomial 76, [32, 72, 35], ⟨145, true, (384801/1000000)⟩⟩, ⟨.polynomial 77, [50, 27, 12], ⟨148, true, (101869/250000)⟩⟩, ⟨.polynomial 78, [73, 28, 26], ⟨478, true, (324199/1000000)⟩⟩, ⟨.polynomial 79, [38, 34, 43], ⟨156, true, (71647/200000)⟩⟩]
def state14 : List Endpoint := [⟨156, true, (71647/200000)⟩, ⟨478, true, (324199/1000000)⟩, ⟨148, true, (101869/250000)⟩, ⟨145, true, (384801/1000000)⟩, ⟨139, true, (29489/62500)⟩, ⟨359, true, (346293/1000000)⟩, ⟨357, true, (22973/62500)⟩, ⟨247, true, (311843/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [62, 0, 31], ⟨168, false, (373221/1000000)⟩⟩, ⟨.polynomial 80, [32, 34, 73], ⟨589, true, (330899/1000000)⟩⟩, ⟨.polynomial 81, [46, 43, 40], ⟨169, true, (332369/1000000)⟩⟩, ⟨.polynomial 82, [22, 44, 53], ⟨189, true, (457783/1000000)⟩⟩, ⟨.polynomial 3, [98, 60, 97, 16, 75], ⟨13, true, (109933/1000000)⟩⟩, ⟨.polynomial 4, [99, 14, 18, 63, 74], ⟨28, true, (24737/200000)⟩⟩, ⟨.polynomial 5, [99, 15, 0, 62, 77], ⟨18, true, (57211/500000)⟩⟩, ⟨.polynomial 8, [101, 86, 2, 15, 76], ⟨123, true, (114787/1000000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (114787/1000000)⟩, ⟨18, true, (57211/500000)⟩, ⟨28, true, (24737/200000)⟩, ⟨13, true, (109933/1000000)⟩, ⟨189, true, (457783/1000000)⟩, ⟨169, true, (332369/1000000)⟩, ⟨589, true, (330899/1000000)⟩, ⟨168, false, (373221/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨123, true, (114787/1000000)⟩, ⟨18, true, (57211/500000)⟩, ⟨189, true, (457783/1000000)⟩, ⟨169, true, (332369/1000000)⟩, ⟨589, true, (330899/1000000)⟩, ⟨168, false, (373221/1000000)⟩, ⟨156, true, (71647/200000)⟩, ⟨478, true, (324199/1000000)⟩, ⟨148, true, (101869/250000)⟩, ⟨145, true, (384801/1000000)⟩, ⟨139, true, (29489/62500)⟩, ⟨359, true, (346293/1000000)⟩, ⟨357, true, (22973/62500)⟩, ⟨247, true, (311843/1000000)⟩, ⟨235, true, (328093/1000000)⟩, ⟨58, true, (2204/3125)⟩, ⟨56, true, (358857/1000000)⟩, ⟨357, false, (529023/1000000)⟩, ⟨35, true, (22113/31250)⟩, ⟨25, true, (110129/250000)⟩, ⟨367, true, (138747/1000000)⟩, ⟨236, true, (142093/1000000)⟩, ⟨378, true, (47857/500000)⟩, ⟨237, true, (142793/1000000)⟩, ⟨578, false, (512291/1000000)⟩, ⟨457, false, (72881/200000)⟩, ⟨347, false, (470939/1000000)⟩, ⟨78, true, (250869/1000000)⟩, ⟨67, true, (32509/250000)⟩, ⟨678, true, (53169/500000)⟩, ⟨468, true, (124861/1000000)⟩, ⟨267, true, (125843/1000000)⟩, ⟨16, true, (25487/250000)⟩, ⟨368, true, (18733/200000)⟩, ⟨178, false, (175373/500000)⟩, ⟨78, false, (413037/1000000)⟩, ⟨167, true, (104237/1000000)⟩, ⟨578, true, (361411/1000000)⟩, ⟨134, false, (665759/1000000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 31, 32, 33, 36, 38, 40, 42, 45, 50, 51, 52, 53, 56, 63, 64, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 10, [0, 39, 65, 58, 46], ⟨138, true, (25161/250000)⟩⟩, ⟨.polynomial 83, [15, 11, 1, 12, 46], ⟨239, true, (110983/500000)⟩⟩, ⟨.polynomial 84, [62, 1, 61, 60, 40], ⟨358, true, (23123/200000)⟩⟩, ⟨.polynomial 11, [43, 15, 71, 61, 52], ⟨157, true, (14867/125000)⟩⟩, ⟨.polynomial 12, [20, 1, 19, 61, 53], ⟨568, true, (15271/125000)⟩⟩, ⟨.polynomial 13, [45, 9, 20, 58, 47], ⟨59, true, (120733/1000000)⟩⟩, ⟨.polynomial 85, [64, 62, 3, 15, 48], ⟨345, true, (64951/500000)⟩⟩, ⟨.polynomial 86, [74, 15, 8, 62, 41], ⟨14, true, (6919/50000)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (6919/50000)⟩, ⟨345, true, (64951/500000)⟩, ⟨59, true, (120733/1000000)⟩, ⟨568, true, (15271/125000)⟩, ⟨157, true, (14867/125000)⟩, ⟨358, true, (23123/200000)⟩, ⟨239, true, (110983/500000)⟩, ⟨138, true, (25161/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [9, 61, 74, 62, 49], ⟨15, true, (108961/1000000)⟩⟩, ⟨.polynomial 87, [64, 63, 17, 5, 52], ⟨178, true, (49083/250000)⟩⟩, ⟨.polynomial 18, [16, 62, 5, 13, 15], ⟨569, true, (198061/1000000)⟩⟩, ⟨.polynomial 88, [79, 1, 78, 48, 46], ⟨157, true, (62791/500000)⟩⟩, ⟨.polynomial 19, [67, 49, 19, 0, 46], ⟨457, true, (3311/15625)⟩⟩, ⟨.polynomial 19, [68, 50, 20, 1, 38], ⟨178, true, (101981/500000)⟩⟩, ⟨.polynomial 89, [13, 66, 47, 16, 19], ⟨389, true, (27993/200000)⟩⟩, ⟨.polynomial 23, [38, 9, 76, 33, 13, 83, 66], ⟨379, true, (37569/250000)⟩⟩]
def state17 : List Endpoint := [⟨379, true, (37569/250000)⟩, ⟨389, true, (27993/200000)⟩, ⟨178, true, (101981/500000)⟩, ⟨457, true, (3311/15625)⟩, ⟨157, true, (62791/500000)⟩, ⟨569, true, (198061/1000000)⟩, ⟨178, true, (49083/250000)⟩, ⟨15, true, (108961/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [80, 84, 71, 35, 29, 7, 64], ⟨127, true, (82911/500000)⟩⟩, ⟨.polynomial 26, [50, 11, 69, 35, 2, 33, 64], ⟨369, true, (18161/125000)⟩⟩, ⟨.polynomial 90, [20, 86, 22, 85, 71, 45, 60], ⟨79, true, (23037/200000)⟩⟩, ⟨.polynomial 28, [7, 84, 5, 33, 56, 19, 61], ⟨237, true, (14307/100000)⟩⟩, ⟨.polynomial 91, [27, 41, 42, 83, 79, 51, 46], ⟨268, true, (14157/100000)⟩⟩, ⟨.polynomial 92, [79, 82, 74, 1, 32, 4, 65], ⟨257, true, (49011/250000)⟩⟩, ⟨.polynomial 32, [14, 79, 54, 15, 91, 80, 71], ⟨146, true, (25857/250000)⟩⟩, ⟨.polynomial 93, [51, 20, 52, 41, 50, 80, 40], ⟨68, true, (214757/1000000)⟩⟩]
def state18 : List Endpoint := [⟨68, true, (214757/1000000)⟩, ⟨146, true, (25857/250000)⟩, ⟨257, true, (49011/250000)⟩, ⟨268, true, (14157/100000)⟩, ⟨237, true, (14307/100000)⟩, ⟨79, true, (23037/200000)⟩, ⟨369, true, (18161/125000)⟩, ⟨127, true, (82911/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨68, true, (214757/1000000)⟩, ⟨146, true, (25857/250000)⟩, ⟨257, true, (49011/250000)⟩, ⟨268, true, (14157/100000)⟩, ⟨79, true, (23037/200000)⟩, ⟨369, true, (18161/125000)⟩, ⟨379, true, (37569/250000)⟩, ⟨178, true, (101981/500000)⟩, ⟨457, true, (3311/15625)⟩, ⟨157, true, (62791/500000)⟩, ⟨569, true, (198061/1000000)⟩, ⟨14, true, (6919/50000)⟩, ⟨358, true, (23123/200000)⟩, ⟨189, true, (457783/1000000)⟩, ⟨169, true, (332369/1000000)⟩, ⟨168, false, (373221/1000000)⟩, ⟨156, true, (71647/200000)⟩, ⟨478, true, (324199/1000000)⟩, ⟨148, true, (101869/250000)⟩, ⟨145, true, (384801/1000000)⟩, ⟨58, true, (2204/3125)⟩, ⟨357, false, (529023/1000000)⟩, ⟨25, true, (110129/250000)⟩, ⟨367, true, (138747/1000000)⟩, ⟨378, true, (47857/500000)⟩, ⟨578, false, (512291/1000000)⟩, ⟨67, true, (32509/250000)⟩, ⟨678, true, (53169/500000)⟩, ⟨468, true, (124861/1000000)⟩, ⟨16, true, (25487/250000)⟩, ⟨368, true, (18733/200000)⟩, ⟨167, true, (104237/1000000)⟩, ⟨578, true, (361411/1000000)⟩, ⟨134, false, (665759/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨689, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 5, 6, 8, 10, 11, 12, 13, 16, 21, 26, 27, 29, 30, 31, 32, 33, 39, 41, 43, 44, 46, 48, 52, 53, 54, 56, 57, 60, 61, 62, 67, 68, 71, 74, 76, 78, 79, 80, 81, 82, 85, 86, 88, 92, 93] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 94, [31, 12, 27, 43, 7, 42, 21], ⟨168, true, (39627/200000)⟩⟩, ⟨.polynomial 36, [39, 44, 14, 43, 15, 13, 16], ⟨359, true, (389963/1000000)⟩⟩, ⟨.polynomial 95, [10, 32, 19, 44, 43, 25, 27], ⟨346, true, (24557/200000)⟩⟩, ⟨.polynomial 37, [19, 9, 34, 1, 12, 8, 38], ⟨567, true, (81687/500000)⟩⟩, ⟨.polynomial 38, [26, 44, 6, 15, 51, 50, 38], ⟨27, true, (46721/250000)⟩⟩, ⟨.polynomial 40, [52, 23, 37, 16, 25, 45, 39], ⟨78, true, (266683/1000000)⟩⟩, ⟨.polynomial 96, [48, 24, 36, 25, 18, 7, 39], ⟨568, true, (64509/500000)⟩⟩, ⟨.polynomial 97, [18, 0, 36, 48, 55, 46, 43], ⟨146, true, (52411/500000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (52411/500000)⟩, ⟨568, true, (64509/500000)⟩, ⟨78, true, (266683/1000000)⟩, ⟨27, true, (46721/250000)⟩, ⟨567, true, (81687/500000)⟩, ⟨346, true, (24557/200000)⟩, ⟨359, true, (389963/1000000)⟩, ⟨168, true, (39627/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 98, [51, 35, 24, 32, 50, 15, 33], ⟨136, true, (248013/1000000)⟩⟩, ⟨.polynomial 56, [56, 35, 5], ⟨56, true, (38641/100000)⟩⟩, ⟨.polynomial 99, [0, 10, 3], ⟨58, true, (146037/200000)⟩⟩, ⟨.polynomial 57, [56, 14, 4], ⟨258, true, (90897/250000)⟩⟩, ⟨.polynomial 100, [9, 3, 4], ⟨134, true, (23781/50000)⟩⟩, ⟨.polynomial 61, [5, 41, 12], ⟨148, true, (213909/500000)⟩⟩, ⟨.polynomial 63, [7, 24, 52], ⟨589, true, (420079/1000000)⟩⟩, ⟨.polynomial 65, [2], ⟨145, false, (26219/50000)⟩⟩]
def state20 : List Endpoint := [⟨145, false, (26219/50000)⟩, ⟨589, true, (420079/1000000)⟩, ⟨148, true, (213909/500000)⟩, ⟨134, true, (23781/50000)⟩, ⟨258, true, (90897/250000)⟩, ⟨58, true, (146037/200000)⟩, ⟨56, true, (38641/100000)⟩, ⟨136, true, (248013/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨145, false, (26219/50000)⟩, ⟨589, true, (420079/1000000)⟩, ⟨148, true, (213909/500000)⟩, ⟨258, true, (90897/250000)⟩, ⟨58, true, (146037/200000)⟩, ⟨78, true, (266683/1000000)⟩, ⟨27, true, (46721/250000)⟩, ⟨79, true, (23037/200000)⟩, ⟨14, true, (6919/50000)⟩, ⟨58, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨147, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 4, 5, 10, 11, 20, 27, 52, 53, 56, 60, 63] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [10, 12, 7, 6, 4, 3, 1], ⟨578, true, (441163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,1, false⟩, [10, 0, 6, 14, 9, 1, 3], ⟨147, false, (89763/1000000)⟩⟩]
def state21 : List Endpoint := [⟨147, false, (89763/1000000)⟩, ⟨578, true, (441163/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  exact false_of_endpoints (index := areaIndex (4,1,7))
    (l := 13) (u := 0) (low := (93/1000)) (high := (89763/1000000))
    hstate21 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hBEP hBFP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmmp
