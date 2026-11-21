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

/-! The scalar contradiction of the RE/SH route Rmmmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmpp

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

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,5) true, Bracket.fact (6,2,8) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb14 := (Bracket.fact (6,9,2) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht13 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (8,9,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb16 := (Bracket.fact (8,9,6) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (4,1,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  let tb22 := (Bracket.fact (6,3,9) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (3,5,7) true) :: tb19
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyTrace_sound (steps := [(⟨3,0,5,6,7⟩, Bracket.fact (3,5,7) true), (⟨5,0,2,7,8⟩, Bracket.fact (5,7,8) true), (⟨6,0,3,8,9⟩, Bracket.fact (6,3,9) false)]) ht19 (by decide +kernel)
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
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
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (-1,[69, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 1 6 8 9
def clause : Clause := [[(1,[168, 359]), (-1,[689, 135]), (-1,[189, 356]), (-1,[169, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (-1,[578, 14]), (1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 5 1 8
def clause : Clause := [[(-1,[15, 678]), (1,[158, 67]), (-1,[18, 567]), (-1,[58, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(-1,[135, 689]), (1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [[(-1,[24, 679]), (-1,[246, 79]), (-1,[46, 279]), (1,[26, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 3 5 1 6
def clause : Clause := [[(-1,[135, 689]), (-1,[156, 389]), (1,[136, 589]), (-1,[356, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,8,9) 6
def clause : Clause := [[(1,[589]), (-1,[568]), (-1,[689]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(-1,[15, 578]), (-1,[57, 158]), (1,[58, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨8,0,3,6,9⟩
def clause : Clause := [[(-1,[38, 689]), (1,[68, 389]), (-1,[89, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (-1,[689, 35]), (-1,[389, 56]), (1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 7 5 1 8 9
def clause : Clause := [[(1,[158, 79]), (-1,[189, 57]), (-1,[589, 17]), (-1,[159, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (1,[68, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(-1,[356, 148]), (1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 1 3 5 6 9
def clause : Clause := [[(-1,[356, 149]), (1,[569, 134]), (-1,[369, 145]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (-1,[157, 489]), (-1,[147, 589]), (1,[457, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 8 9 5 1 6 7
def clause : Clause := [[(-1,[156, 789]), (-1,[167, 589]), (1,[567, 189]), (-1,[157, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 8 0 4 1 6
def clause : Clause := [[(-1,[14, 568]), (1,[146, 58]), (-1,[16, 458]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(1,[14, 178]), (-1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (-1,[17, 578]), (1,[78, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [[(-1,[147, 789]), (-1,[478, 179]), (1,[479, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (-1,[356, 78]), (-1,[56, 378]), (1,[36, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 7 4 5 6 8
def clause : Clause := [[(1,[456, 78]), (-1,[568, 47]), (-1,[468, 57]), (-1,[458, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 3 6 4 5 7 8
def clause : Clause := [[(-1,[457, 368]), (1,[578, 346]), (-1,[478, 356]), (-1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 5 6 2 3 4 8
def clause : Clause := [[(1,[234, 568]), (-1,[348, 256]), (-1,[248, 356]), (-1,[238, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 5 8 4 1 6 9
def clause : Clause := [[(-1,[146, 589]), (-1,[169, 458]), (1,[469, 158]), (-1,[149, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 6 8 4 5 1 7
def clause : Clause := [[(-1,[145, 678]), (-1,[157, 468]), (-1,[147, 568]), (1,[457, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 7 8 3 5 1 6
def clause : Clause := [[(-1,[135, 678]), (-1,[156, 378]), (1,[136, 578]), (-1,[356, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C125

namespace C126
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨0,4,1,7,8⟩
def clause : Clause := [[(1,[14, 78]), (-1,[47, 18]), (-1,[48, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [[(1,[16, 178]), (-1,[17, 168]), (-1,[18, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (1,[67, 168]), (-1,[68, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(-1,[356, 168]), (1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,5,1,7,8⟩
def clause : Clause := [[(-1,[156, 678]), (1,[567, 168]), (-1,[568, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (-1,[57, 467]), (1,[67, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(1,[47, 167]), (-1,[17, 467]), (-1,[67, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (-1,[17, 567]), (1,[67, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨8,0,5,1,7⟩
def clause : Clause := [[(-1,[58, 178]), (-1,[18, 578]), (1,[78, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.2
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    signed_clause hs C125.terms (by simpa [C125.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 64, 39], ⟨269, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [4, 45, 28], ⟨479, false, (194791/500000)⟩⟩, ⟨.polynomial 2, [4, 39, 34], ⟨168, false, (46733/100000)⟩⟩, ⟨.polynomial 3, [5, 39, 34], ⟨178, false, (46733/100000)⟩⟩, ⟨.polynomial 4, [89, 81, 86, 85, 24], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [90, 79, 88, 85, 22], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [88, 80, 0, 83, 26], ⟨18, true, (107453/1000000)⟩⟩, ⟨.polynomial 7, [91, 67, 89, 70, 17], ⟨29, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (103239/1000000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨178, false, (46733/100000)⟩, ⟨168, false, (46733/100000)⟩, ⟨479, false, (194791/500000)⟩, ⟨269, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [93, 60, 3, 75, 25], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 9, [94, 58, 90, 75, 21], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 10, [1, 59, 76, 62, 22], ⟨138, true, (98979/1000000)⟩⟩, ⟨.polynomial 11, [90, 74, 89, 75, 32], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [89, 62, 87, 64, 29], ⟨157, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [89, 62, 87, 64, 30], ⟨568, true, (103239/1000000)⟩⟩, ⟨.polynomial 14, [96, 56, 85, 79, 22], ⟨14, true, (22731/200000)⟩⟩, ⟨.polynomial 15, [8, 49, 86, 50, 15], ⟨15, true, (108021/1000000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (108021/1000000)⟩, ⟨14, true, (22731/200000)⟩, ⟨568, true, (103239/1000000)⟩, ⟨157, true, (103239/1000000)⟩, ⟨469, true, (131143/1000000)⟩, ⟨138, true, (98979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 39, 2, 44, 13], ⟨569, true, (29289/250000)⟩⟩, ⟨.polynomial 17, [61, 48, 55, 4, 13], ⟨457, true, (29289/250000)⟩⟩, ⟨.polynomial 18, [71, 53, 7, 64, 22], ⟨358, true, (97939/1000000)⟩⟩, ⟨.polynomial 19, [11, 61, 90, 82, 33], ⟨129, true, (55607/500000)⟩⟩, ⟨.polynomial 20, [83, 44, 78, 8, 19], ⟨479, true, (22227/200000)⟩⟩, ⟨.polynomial 21, [77, 96, 65, 102, 75, 5, 37], ⟨137, true, (194421/1000000)⟩⟩, ⟨.polynomial 22, [7, 73, 95, 79, 101, 74, 39], ⟨146, true, (247/2500)⟩⟩, ⟨.polynomial 23, [46, 104, 91, 74, 93, 4, 29], ⟨68, true, (156461/1000000)⟩⟩]
def state2 : List Endpoint := [⟨68, true, (156461/1000000)⟩, ⟨146, true, (247/2500)⟩, ⟨137, true, (194421/1000000)⟩, ⟨479, true, (22227/200000)⟩, ⟨129, true, (55607/500000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨457, true, (29289/250000)⟩, ⟨569, true, (29289/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [47, 76, 50, 75, 52, 5, 30], ⟨168, true, (156461/1000000)⟩⟩, ⟨.polynomial 25, [108, 69, 86, 10, 100, 90, 30], ⟨27, true, (132019/1000000)⟩⟩, ⟨.polynomial 26, [107, 70, 76, 11, 101, 82, 31], ⟨37, true, (1179/5000)⟩⟩, ⟨.polynomial 27, [102, 70, 58, 12, 101, 71, 32], ⟨78, true, (13269/62500)⟩⟩, ⟨.polynomial 28, [52, 93, 86, 5, 87, 72, 31], ⟨267, true, (64809/500000)⟩⟩, ⟨.polynomial 29, [13, 67, 22, 11, 103, 73, 31], ⟨47, true, (63901/500000)⟩⟩, ⟨.polynomial 30, [111, 5, 81, 23, 106, 19, 32], ⟨36, true, (174177/1000000)⟩⟩, ⟨.polynomial 31, [15, 56, 24, 64, 105, 60, 33], ⟨67, true, (25193/250000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (25193/250000)⟩, ⟨36, true, (174177/1000000)⟩, ⟨47, true, (63901/500000)⟩, ⟨267, true, (64809/500000)⟩, ⟨78, true, (13269/62500)⟩, ⟨37, true, (1179/5000)⟩, ⟨27, true, (132019/1000000)⟩, ⟨168, true, (156461/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [84, 57, 21, 65, 13, 61, 34], ⟨367, true, (24679/250000)⟩⟩, ⟨.polynomial 33, [85, 56, 22, 16, 14, 61, 35], ⟨369, true, (30817/250000)⟩⟩, ⟨.polynomial 34, [118, 58, 98, 103, 113, 92, 32], ⟨26, true, (111003/1000000)⟩⟩, ⟨.polynomial 35, [100, 59, 12, 93, 99, 62, 33], ⟨126, true, (147101/1000000)⟩⟩, ⟨.polynomial 36, [88, 59, 73, 84, 87, 62, 37], ⟨136, true, (84167/500000)⟩⟩, ⟨.polynomial 37, [2, 116, 101], ⟨24, true, (297003/1000000)⟩⟩, ⟨.polynomial 38, [12, 113, 99], ⟨25, true, (318019/1000000)⟩⟩, ⟨.polynomial 39, [8, 118, 94], ⟨34, true, (360177/1000000)⟩⟩]
def state4 : List Endpoint := [⟨34, true, (360177/1000000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨24, true, (297003/1000000)⟩, ⟨136, true, (84167/500000)⟩, ⟨126, true, (147101/1000000)⟩, ⟨26, true, (111003/1000000)⟩, ⟨369, true, (30817/250000)⟩, ⟨367, true, (24679/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨34, true, (360177/1000000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨24, true, (297003/1000000)⟩, ⟨136, true, (84167/500000)⟩, ⟨126, true, (147101/1000000)⟩, ⟨26, true, (111003/1000000)⟩, ⟨369, true, (30817/250000)⟩, ⟨367, true, (24679/250000)⟩, ⟨67, true, (25193/250000)⟩, ⟨36, true, (174177/1000000)⟩, ⟨47, true, (63901/500000)⟩, ⟨267, true, (64809/500000)⟩, ⟨78, true, (13269/62500)⟩, ⟨37, true, (1179/5000)⟩, ⟨168, true, (156461/1000000)⟩, ⟨68, true, (156461/1000000)⟩, ⟨146, true, (247/2500)⟩, ⟨137, true, (194421/1000000)⟩, ⟨479, true, (22227/200000)⟩, ⟨129, true, (55607/500000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨457, true, (29289/250000)⟩, ⟨569, true, (29289/250000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨14, true, (22731/200000)⟩, ⟨568, true, (103239/1000000)⟩, ⟨157, true, (103239/1000000)⟩, ⟨138, true, (98979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 40, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 73, 74, 75, 78, 80, 81, 84, 85, 86, 87, 91, 92, 93, 95, 97, 98, 101, 102, 103, 104, 105, 106, 107, 109, 111, 112, 114, 115, 119, 121, 122, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [48, 13, 87], ⟨357, false, (109539/200000)⟩⟩, ⟨.polynomial 41, [11, 88, 22], ⟨45, true, (168979/500000)⟩⟩, ⟨.polynomial 42, [90, 17, 66], ⟨48, true, (342461/1000000)⟩⟩, ⟨.polynomial 43, [13, 86, 21], ⟨49, true, (331937/1000000)⟩⟩, ⟨.polynomial 44, [91, 12, 64], ⟨56, true, (71693/250000)⟩⟩, ⟨.polynomial 45, [84, 16, 70], ⟨247, true, (157809/500000)⟩⟩, ⟨.polynomial 46, [17, 81, 61], ⟨269, true, (157809/500000)⟩⟩, ⟨.polynomial 47, [77, 14, 67], ⟨357, true, (71179/250000)⟩⟩]
def state5 : List Endpoint := [⟨357, true, (71179/250000)⟩, ⟨269, true, (157809/500000)⟩, ⟨247, true, (157809/500000)⟩, ⟨56, true, (71693/250000)⟩, ⟨49, true, (331937/1000000)⟩, ⟨48, true, (342461/1000000)⟩, ⟨45, true, (168979/500000)⟩, ⟨357, false, (109539/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [78, 14, 30], ⟨359, true, (20839/62500)⟩⟩, ⟨.polynomial 49, [30, 75, 35], ⟨145, true, (62679/200000)⟩⟩, ⟨.polynomial 50, [26, 74, 24], ⟨148, true, (348261/1000000)⟩⟩, ⟨.polynomial 51, [37, 71, 69], ⟨156, true, (289239/1000000)⟩⟩, ⟨.polynomial 52, [46, 37, 26], ⟨156, false, (57963/100000)⟩⟩, ⟨.polynomial 53, [73, 38, 69], ⟨578, true, (289239/1000000)⟩⟩, ⟨.polynomial 54, [37], ⟨13, true, (108021/1000000)⟩⟩, ⟨.polynomial 55, [5], ⟨134, false, (137321/200000)⟩⟩]
def state6 : List Endpoint := [⟨134, false, (137321/200000)⟩, ⟨13, true, (108021/1000000)⟩, ⟨578, true, (289239/1000000)⟩, ⟨156, false, (57963/100000)⟩, ⟨156, true, (289239/1000000)⟩, ⟨148, true, (348261/1000000)⟩, ⟨145, true, (62679/200000)⟩, ⟨359, true, (20839/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [87], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [69, 96, 105, 22, 68, 64], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [70, 97, 106, 23, 68, 63], ⟨69, false, (345327/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [71, 98, 107, 24, 49, 59], ⟨269, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [72, 99, 108, 25, 16, 98], ⟨469, true, (69139/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [70, 94, 109, 30, 106, 38, 87], ⟨167, true, (104237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [70, 92, 17, 31, 108, 42], ⟨568, true, (1321/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [71, 15, 110, 36, 72, 6], ⟨347, false, (303397/500000)⟩⟩]
def state7 : List Endpoint := [⟨347, false, (303397/500000)⟩, ⟨568, true, (1321/12500)⟩, ⟨167, true, (104237/1000000)⟩, ⟨469, true, (69139/500000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨69, false, (345327/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [72, 16, 111, 37, 55, 51, 58], ⟨178, false, (432223/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 85, 33, 112, 109, 86, 82], ⟨179, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 3, 41, 21, 117, 108, 107], ⟨236, true, (63101/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,4, true⟩, [71, 13, 39, 114, 74, 24], ⟨47, false, (70551/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [72, 14, 40, 115, 51, 90], ⟨157, true, (54641/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [10, 84, 112, 37, 27, 98, 96], ⟨457, true, (3937/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [72, 99, 107, 109, 111, 102, 50], ⟨368, true, (18733/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [72, 47, 35, 110, 70, 66], ⟨169, false, (51451/100000)⟩⟩]
def state8 : List Endpoint := [⟨169, false, (51451/100000)⟩, ⟨368, true, (18733/200000)⟩, ⟨457, true, (3937/31250)⟩, ⟨157, true, (54641/500000)⟩, ⟨47, false, (70551/200000)⟩, ⟨236, true, (63101/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨178, false, (432223/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [72, 11, 25, 111, 122, 56, 116], ⟨16, true, (100437/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [73, 51, 108, 27, 123, 57, 117], ⟨17, true, (95191/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [14, 89, 109, 45, 112, 13], ⟨479, true, (1931/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [11, 100, 42, 108, 26, 102, 94], ⟨569, true, (16231/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [74, 24, 39, 106, 56, 98], ⟨568, true, (21191/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [36, 97, 44, 107, 109, 105, 100], ⟨468, true, (124583/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [74, 9, 104, 8, 40, 39, 128], ⟨27, true, (16809/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [75, 10, 105, 9, 39, 128, 24], ⟨37, true, (15661/62500)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (15661/62500)⟩, ⟨27, true, (16809/100000)⟩, ⟨468, true, (124583/1000000)⟩, ⟨568, true, (21191/200000)⟩, ⟨569, true, (16231/125000)⟩, ⟨479, true, (1931/15625)⟩, ⟨17, true, (95191/1000000)⟩, ⟨16, true, (100437/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨37, true, (15661/62500)⟩, ⟨27, true, (16809/100000)⟩, ⟨468, true, (124583/1000000)⟩, ⟨568, true, (21191/200000)⟩, ⟨569, true, (16231/125000)⟩, ⟨479, true, (1931/15625)⟩, ⟨17, true, (95191/1000000)⟩, ⟨16, true, (100437/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨368, true, (18733/200000)⟩, ⟨457, true, (3937/31250)⟩, ⟨157, true, (54641/500000)⟩, ⟨47, false, (70551/200000)⟩, ⟨236, true, (63101/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨178, false, (432223/1000000)⟩, ⟨167, true, (104237/1000000)⟩, ⟨469, true, (69139/500000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (137321/200000)⟩, ⟨156, false, (57963/100000)⟩, ⟨148, true, (348261/1000000)⟩, ⟨145, true, (62679/200000)⟩, ⟨357, true, (71179/250000)⟩, ⟨269, true, (157809/500000)⟩, ⟨247, true, (157809/500000)⟩, ⟨56, true, (71693/250000)⟩, ⟨48, true, (342461/1000000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨369, true, (30817/250000)⟩, ⟨367, true, (24679/250000)⟩, ⟨47, true, (63901/500000)⟩, ⟨146, true, (247/2500)⟩, ⟨137, true, (194421/1000000)⟩, ⟨129, true, (55607/500000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨138, true, (98979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 23, 24, 27, 29, 30, 32, 33, 34, 35, 37, 41, 46, 47, 50, 56, 57, 59, 60, 63, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 91, 92, 93, 94, 95, 96, 100, 101, 102, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 11, 67, 10, 87, 27, 7], ⟨67, true, (7871/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [47, 12, 68, 11, 29, 86, 42], ⟨78, true, (61711/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [48, 13, 69, 12, 21, 22], ⟨347, false, (123687/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [49, 14, 70, 13, 72, 47], ⟨578, false, (526699/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [50, 15, 71, 14, 26, 69], ⟨178, true, (35651/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [26, 21, 68, 16, 87, 45, 18], ⟨237, true, (35451/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,2, false⟩, [2, 68, 9, 69, 35, 7, 48], ⟨26, true, (4819/31250)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 69, 10, 70, 95, 7, 46], ⟨36, true, (29179/125000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (29179/125000)⟩, ⟨26, true, (4819/31250)⟩, ⟨237, true, (35451/250000)⟩, ⟨178, true, (35651/200000)⟩, ⟨578, false, (526699/1000000)⟩, ⟨347, false, (123687/250000)⟩, ⟨78, true, (61711/250000)⟩, ⟨67, true, (7871/62500)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [4, 70, 11, 71, 90, 2, 89], ⟨236, true, (6783/50000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [5, 71, 12, 72, 81, 43, 47], ⟨136, true, (111621/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [6, 72, 13, 73, 75, 5], ⟨168, true, (158399/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [19, 72, 25, 27, 34, 81, 79], ⟨457, true, (132837/1000000)⟩⟩, ⟨.polynomial 57, [5, 99, 91], ⟨24, true, (21263/62500)⟩⟩, ⟨.polynomial 58, [14, 99, 89], ⟨25, true, (35409/100000)⟩⟩, ⟨.polynomial 59, [70, 6, 85], ⟨56, false, (550063/1000000)⟩⟩, ⟨.polynomial 60, [71, 15, 101], ⟨357, false, (532919/1000000)⟩⟩]
def state11 : List Endpoint := [⟨357, false, (532919/1000000)⟩, ⟨56, false, (550063/1000000)⟩, ⟨25, true, (35409/100000)⟩, ⟨24, true, (21263/62500)⟩, ⟨457, true, (132837/1000000)⟩, ⟨168, true, (158399/1000000)⟩, ⟨136, true, (111621/500000)⟩, ⟨236, true, (6783/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [48, 99, 21], ⟨49, true, (172193/500000)⟩⟩, ⟨.polynomial 62, [103, 16, 80], ⟨56, true, (4874/15625)⟩⟩, ⟨.polynomial 63, [71, 0, 21], ⟨68, false, (114651/250000)⟩⟩, ⟨.polynomial 64, [17, 102, 78], ⟨89, true, (108211/250000)⟩⟩, ⟨.polynomial 65, [11, 97, 91], ⟨235, true, (16083/50000)⟩⟩, ⟨.polynomial 66, [92, 51, 25], ⟨359, true, (86529/250000)⟩⟩, ⟨.polynomial 67, [10, 89, 33], ⟨145, true, (335119/1000000)⟩⟩, ⟨.polynomial 68, [56, 25, 12], ⟨148, true, (190891/500000)⟩⟩]
def state12 : List Endpoint := [⟨148, true, (190891/500000)⟩, ⟨145, true, (335119/1000000)⟩, ⟨359, true, (86529/250000)⟩, ⟨235, true, (16083/50000)⟩, ⟨89, true, (108211/250000)⟩, ⟨68, false, (114651/250000)⟩, ⟨56, true, (4874/15625)⟩, ⟨49, true, (172193/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 1, [91, 29, 38], ⟨149, true, (169279/500000)⟩⟩, ⟨.polynomial 69, [91, 27, 87], ⟨478, true, (310583/1000000)⟩⟩, ⟨.polynomial 70, [28, 43, 86], ⟨489, true, (355861/1000000)⟩⟩, ⟨.polynomial 71, [38, 90, 43], ⟨156, true, (306519/1000000)⟩⟩, ⟨.polynomial 72, [91, 31, 90], ⟨578, true, (58391/200000)⟩⟩, ⟨.polynomial 73, [32, 33, 89], ⟨589, true, (328803/1000000)⟩⟩, ⟨.polynomial 74, [46, 44, 91], ⟨169, true, (319211/1000000)⟩⟩, ⟨.polynomial 75, [26, 45, 90], ⟨189, true, (393229/1000000)⟩⟩]
def state13 : List Endpoint := [⟨189, true, (393229/1000000)⟩, ⟨169, true, (319211/1000000)⟩, ⟨589, true, (328803/1000000)⟩, ⟨578, true, (58391/200000)⟩, ⟨156, true, (306519/1000000)⟩, ⟨489, true, (355861/1000000)⟩, ⟨478, true, (310583/1000000)⟩, ⟨149, true, (169279/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨189, true, (393229/1000000)⟩, ⟨169, true, (319211/1000000)⟩, ⟨589, true, (328803/1000000)⟩, ⟨578, true, (58391/200000)⟩, ⟨156, true, (306519/1000000)⟩, ⟨489, true, (355861/1000000)⟩, ⟨478, true, (310583/1000000)⟩, ⟨149, true, (169279/500000)⟩, ⟨148, true, (190891/500000)⟩, ⟨145, true, (335119/1000000)⟩, ⟨359, true, (86529/250000)⟩, ⟨235, true, (16083/50000)⟩, ⟨89, true, (108211/250000)⟩, ⟨68, false, (114651/250000)⟩, ⟨56, true, (4874/15625)⟩, ⟨49, true, (172193/500000)⟩, ⟨357, false, (532919/1000000)⟩, ⟨56, false, (550063/1000000)⟩, ⟨25, true, (35409/100000)⟩, ⟨24, true, (21263/62500)⟩, ⟨136, true, (111621/500000)⟩, ⟨36, true, (29179/125000)⟩, ⟨26, true, (4819/31250)⟩, ⟨347, false, (123687/250000)⟩, ⟨78, true, (61711/250000)⟩, ⟨67, true, (7871/62500)⟩, ⟨468, true, (124583/1000000)⟩, ⟨17, true, (95191/1000000)⟩, ⟨16, true, (100437/1000000)⟩, ⟨368, true, (18733/200000)⟩, ⟨47, false, (70551/200000)⟩, ⟨178, false, (432223/1000000)⟩, ⟨167, true, (104237/1000000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (137321/200000)⟩, ⟨357, true, (71179/250000)⟩, ⟨269, true, (157809/500000)⟩, ⟨247, true, (157809/500000)⟩, ⟨367, true, (24679/250000)⟩, ⟨129, true, (55607/500000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 29, 30, 31, 34, 38, 39, 41, 44, 47, 48, 50, 51, 52, 56, 57, 58, 63, 67, 68, 69, 71, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 118, 119, 120, 121, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 4, [86, 42, 85, 84, 57], ⟨13, true, (54049/500000)⟩⟩, ⟨.polynomial 5, [87, 82, 19, 44, 57], ⟨28, true, (112903/1000000)⟩⟩, ⟨.polynomial 6, [87, 83, 0, 44, 59], ⟨18, true, (55607/500000)⟩⟩, ⟨.polynomial 7, [22, 43, 88, 79, 53], ⟨29, true, (116803/1000000)⟩⟩, ⟨.polynomial 8, [90, 74, 3, 15, 60], ⟨123, true, (56653/500000)⟩⟩, ⟨.polynomial 9, [91, 46, 89, 84, 57], ⟨38, true, (9781/100000)⟩⟩, ⟨.polynomial 10, [1, 47, 85, 76, 58], ⟨138, true, (100451/1000000)⟩⟩, ⟨.polynomial 76, [79, 0, 78, 77, 42], ⟨358, true, (11207/100000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (11207/100000)⟩, ⟨138, true, (100451/1000000)⟩, ⟨38, true, (9781/100000)⟩, ⟨123, true, (56653/500000)⟩, ⟨29, true, (116803/1000000)⟩, ⟨18, true, (55607/500000)⟩, ⟨28, true, (112903/1000000)⟩, ⟨13, true, (54049/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [91, 84, 23, 85, 66], ⟨469, true, (34989/250000)⟩⟩, ⟨.polynomial 77, [51, 12, 91, 73, 62], ⟨157, true, (109617/1000000)⟩⟩, ⟨.polynomial 78, [52, 12, 91, 73, 55], ⟨59, true, (119213/1000000)⟩⟩, ⟨.polynomial 14, [96, 18, 91, 89, 59], ⟨14, true, (61639/500000)⟩⟩, ⟨.polynomial 15, [9, 75, 92, 76, 56], ⟨15, true, (6783/62500)⟩⟩, ⟨.polynomial 17, [79, 16, 19, 3, 44], ⟨457, true, (70793/500000)⟩⟩, ⟨.polynomial 79, [8, 74, 26, 43, 27], ⟨389, true, (54119/500000)⟩⟩, ⟨.polynomial 20, [91, 76, 88, 6, 48], ⟨479, true, (123833/1000000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (123833/1000000)⟩, ⟨389, true, (54119/500000)⟩, ⟨457, true, (70793/500000)⟩, ⟨15, true, (6783/62500)⟩, ⟨14, true, (61639/500000)⟩, ⟨59, true, (119213/1000000)⟩, ⟨157, true, (109617/1000000)⟩, ⟨469, true, (34989/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [45, 5, 76, 100, 1, 30, 69], ⟨369, true, (3903/31250)⟩⟩, ⟨.polynomial 81, [83, 98, 23, 4, 25, 99, 72], ⟨178, true, (193847/1000000)⟩⟩, ⟨.polynomial 82, [18, 100, 20, 45, 81, 42, 63], ⟨79, true, (27053/250000)⟩⟩, ⟨.polynomial 22, [7, 88, 47, 91, 102, 89, 75], ⟨146, true, (100869/1000000)⟩⟩, ⟨.polynomial 83, [45, 12, 82, 104, 44, 89, 36], ⟨68, true, (19067/100000)⟩⟩, ⟨.polynomial 24, [81, 91, 21, 90, 22, 13, 68], ⟨168, true, (18179/100000)⟩⟩, ⟨.polynomial 84, [31, 51, 30, 91, 89, 42, 67], ⟨346, true, (20887/200000)⟩⟩, ⟨.polynomial 28, [84, 101, 96, 3, 60, 89, 69], ⟨267, true, (135869/1000000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (135869/1000000)⟩, ⟨346, true, (20887/200000)⟩, ⟨168, true, (18179/100000)⟩, ⟨68, true, (19067/100000)⟩, ⟨146, true, (100869/1000000)⟩, ⟨79, true, (27053/250000)⟩, ⟨178, true, (193847/1000000)⟩, ⟨369, true, (3903/31250)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [93, 90, 63, 33, 60, 4, 59], ⟨567, true, (20521/200000)⟩⟩, ⟨.polynomial 86, [94, 33, 54, 34, 17, 5, 60], ⟨568, true, (28473/250000)⟩⟩, ⟨.polynomial 87, [95, 33, 9, 35, 36, 6, 61], ⟨569, true, (4927/31250)⟩⟩, ⟨.polynomial 88, [112, 11, 107, 65, 23, 93, 57], ⟨129, true, (2933/20000)⟩⟩, ⟨.polynomial 29, [15, 34, 25, 14, 109, 94, 73], ⟨47, true, (135817/1000000)⟩⟩, ⟨.polynomial 32, [99, 91, 22, 4, 21, 61, 74], ⟨367, true, (51547/500000)⟩⟩, ⟨.polynomial 33, [100, 90, 23, 3, 22, 31, 75], ⟨369, true, (34597/250000)⟩⟩, ⟨.polynomial 89, [40, 90, 21, 36, 97, 33, 75], ⟨457, true, (146019/1000000)⟩⟩]
def state17 : List Endpoint := [⟨457, true, (146019/1000000)⟩, ⟨369, true, (34597/250000)⟩, ⟨367, true, (51547/500000)⟩, ⟨47, true, (135817/1000000)⟩, ⟨129, true, (2933/20000)⟩, ⟨569, true, (4927/31250)⟩, ⟨568, true, (28473/250000)⟩, ⟨567, true, (20521/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨457, true, (146019/1000000)⟩, ⟨369, true, (34597/250000)⟩, ⟨367, true, (51547/500000)⟩, ⟨47, true, (135817/1000000)⟩, ⟨129, true, (2933/20000)⟩, ⟨569, true, (4927/31250)⟩, ⟨568, true, (28473/250000)⟩, ⟨267, true, (135869/1000000)⟩, ⟨346, true, (20887/200000)⟩, ⟨168, true, (18179/100000)⟩, ⟨68, true, (19067/100000)⟩, ⟨146, true, (100869/1000000)⟩, ⟨79, true, (27053/250000)⟩, ⟨178, true, (193847/1000000)⟩, ⟨479, true, (123833/1000000)⟩, ⟨15, true, (6783/62500)⟩, ⟨14, true, (61639/500000)⟩, ⟨157, true, (109617/1000000)⟩, ⟨358, true, (11207/100000)⟩, ⟨138, true, (100451/1000000)⟩, ⟨38, true, (9781/100000)⟩, ⟨123, true, (56653/500000)⟩, ⟨29, true, (116803/1000000)⟩, ⟨18, true, (55607/500000)⟩, ⟨169, true, (319211/1000000)⟩, ⟨589, true, (328803/1000000)⟩, ⟨156, true, (306519/1000000)⟩, ⟨478, true, (310583/1000000)⟩, ⟨235, true, (16083/50000)⟩, ⟨56, false, (550063/1000000)⟩, ⟨25, true, (35409/100000)⟩, ⟨24, true, (21263/62500)⟩, ⟨136, true, (111621/500000)⟩, ⟨36, true, (29179/125000)⟩, ⟨26, true, (4819/31250)⟩, ⟨347, false, (123687/250000)⟩, ⟨78, true, (61711/250000)⟩, ⟨67, true, (7871/62500)⟩, ⟨468, true, (124583/1000000)⟩, ⟨17, true, (95191/1000000)⟩, ⟨167, true, (104237/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 22, 24, 25, 26, 27, 28, 29, 33, 34, 36, 38, 43, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 64, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 90, [26, 57, 40, 25, 17, 58, 42], ⟨567, true, (105759/1000000)⟩⟩, ⟨.polynomial 39, [34, 82, 9], ⟨34, true, (430867/1000000)⟩⟩, ⟨.polynomial 42, [83, 12, 40], ⟨48, true, (408253/1000000)⟩⟩, ⟨.polynomial 43, [6, 15, 17], ⟨49, true, (183931/500000)⟩⟩, ⟨.polynomial 44, [84, 41, 3], ⟨56, true, (64939/200000)⟩⟩, ⟨.polynomial 45, [80, 12, 68], ⟨247, true, (321869/1000000)⟩⟩, ⟨.polynomial 46, [13, 77, 65], ⟨269, true, (321869/1000000)⟩⟩, ⟨.polynomial 91, [15, 39, 18], ⟨134, true, (214273/500000)⟩⟩]
def state18 : List Endpoint := [⟨134, true, (214273/500000)⟩, ⟨269, true, (321869/1000000)⟩, ⟨247, true, (321869/1000000)⟩, ⟨56, true, (64939/200000)⟩, ⟨49, true, (183931/500000)⟩, ⟨48, true, (408253/1000000)⟩, ⟨34, true, (430867/1000000)⟩, ⟨567, true, (105759/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [75, 10, 7], ⟨357, true, (301853/1000000)⟩⟩, ⟨.polynomial 48, [76, 10, 14], ⟨359, true, (97263/250000)⟩⟩, ⟨.polynomial 49, [10, 74, 27], ⟨145, true, (87159/250000)⟩⟩, ⟨.polynomial 52, [54, 17, 20], ⟨156, false, (16989/31250)⟩⟩, ⟨.polynomial 53, [11, 18, 72], ⟨578, true, (312651/1000000)⟩⟩, ⟨.polynomial 54, [28], ⟨13, true, (6783/62500)⟩⟩, ⟨.polynomial 55, [3], ⟨134, false, (162841/250000)⟩⟩, ⟨.polynomial 55, [7], ⟨145, false, (285727/500000)⟩⟩]
def state19 : List Endpoint := [⟨145, false, (285727/500000)⟩, ⟨134, false, (162841/250000)⟩, ⟨13, true, (6783/62500)⟩, ⟨578, true, (312651/1000000)⟩, ⟨156, false, (16989/31250)⟩, ⟨145, true, (87159/250000)⟩, ⟨359, true, (97263/250000)⟩, ⟨357, true, (301853/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [72, 91, 97, 50, 38, 63], ⟨269, false, (624479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [73, 92, 98, 51, 13, 91], ⟨469, true, (1789/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [72, 85, 13, 51, 38, 69], ⟨68, false, (211283/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 86, 14, 52, 16, 88, 84], ⟨468, true, (126449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [74, 87, 15, 53, 99, 38], ⟨568, true, (7197/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [73, 1, 31, 102, 60, 85, 34], ⟨167, true, (105823/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [51, 21, 59, 102, 100, 83, 46], ⟨179, true, (26249/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 2, 33, 18, 107, 51, 100], ⟨236, true, (71371/500000)⟩⟩]
def state20 : List Endpoint := [⟨236, true, (71371/500000)⟩, ⟨179, true, (26249/200000)⟩, ⟨167, true, (105823/1000000)⟩, ⟨568, true, (7197/62500)⟩, ⟨468, true, (126449/1000000)⟩, ⟨68, false, (211283/500000)⟩, ⟨469, true, (1789/12500)⟩, ⟨269, false, (624479/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [75, 11, 60, 104, 78, 42], ⟨357, false, (524759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [76, 12, 61, 105, 40, 87], ⟨157, true, (112349/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [77, 13, 62, 106, 49, 69], ⟨178, false, (51401/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [76, 93, 100, 102, 104, 96, 45], ⟨368, true, (9557/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [75, 42, 99, 22, 111, 44, 106], ⟨17, true, (24053/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [12, 88, 100, 36, 103, 11], ⟨479, true, (124667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 41, 62, 38, 114, 61, 113], ⟨26, true, (7109/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [66, 94, 33, 39, 17, 47, 2], ⟨16, true, (104167/1000000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (104167/1000000)⟩, ⟨26, true, (7109/40000)⟩, ⟨479, true, (124667/1000000)⟩, ⟨17, true, (24053/250000)⟩, ⟨368, true, (9557/100000)⟩, ⟨178, false, (51401/125000)⟩, ⟨157, true, (112349/1000000)⟩, ⟨357, false, (524759/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [7, 31, 34, 99, 101, 97, 59], ⟨468, true, (3289/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [17, 7, 97, 33, 64, 63, 116], ⟨27, true, (46023/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 8, 98, 34, 32, 116, 20], ⟨37, true, (267181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [19, 9, 99, 35, 116, 30, 3], ⟨67, true, (3339/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [20, 10, 100, 36, 33, 115, 59], ⟨78, true, (33057/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [21, 11, 101, 37, 78, 22], ⟨347, false, (4671/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [22, 12, 102, 38, 30, 106], ⟨137, true, (49299/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [23, 13, 103, 39, 104, 82], ⟨578, false, (519437/1000000)⟩⟩]
def state22 : List Endpoint := [⟨578, false, (519437/1000000)⟩, ⟨137, true, (49299/250000)⟩, ⟨347, false, (4671/10000)⟩, ⟨78, true, (33057/125000)⟩, ⟨67, true, (3339/25000)⟩, ⟨37, true, (267181/1000000)⟩, ⟨27, true, (46023/250000)⟩, ⟨468, true, (3289/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨578, false, (519437/1000000)⟩, ⟨137, true, (49299/250000)⟩, ⟨347, false, (4671/10000)⟩, ⟨78, true, (33057/125000)⟩, ⟨67, true, (3339/25000)⟩, ⟨37, true, (267181/1000000)⟩, ⟨27, true, (46023/250000)⟩, ⟨468, true, (3289/25000)⟩, ⟨16, true, (104167/1000000)⟩, ⟨26, true, (7109/40000)⟩, ⟨479, true, (124667/1000000)⟩, ⟨17, true, (24053/250000)⟩, ⟨368, true, (9557/100000)⟩, ⟨178, false, (51401/125000)⟩, ⟨157, true, (112349/1000000)⟩, ⟨236, true, (71371/500000)⟩, ⟨179, true, (26249/200000)⟩, ⟨167, true, (105823/1000000)⟩, ⟨568, true, (7197/62500)⟩, ⟨68, false, (211283/500000)⟩, ⟨269, false, (624479/1000000)⟩, ⟨134, false, (162841/250000)⟩, ⟨13, true, (6783/62500)⟩, ⟨156, false, (16989/31250)⟩, ⟨359, true, (97263/250000)⟩, ⟨357, true, (301853/1000000)⟩, ⟨269, true, (321869/1000000)⟩, ⟨567, true, (105759/1000000)⟩, ⟨457, true, (146019/1000000)⟩, ⟨369, true, (34597/250000)⟩, ⟨367, true, (51547/500000)⟩, ⟨47, true, (135817/1000000)⟩, ⟨129, true, (2933/20000)⟩, ⟨569, true, (4927/31250)⟩, ⟨168, true, (18179/100000)⟩, ⟨146, true, (100869/1000000)⟩, ⟨79, true, (27053/250000)⟩, ⟨178, true, (193847/1000000)⟩, ⟨15, true, (6783/62500)⟩, ⟨358, true, (11207/100000)⟩, ⟨138, true, (100451/1000000)⟩, ⟨38, true, (9781/100000)⟩, ⟨123, true, (56653/500000)⟩, ⟨235, true, (16083/50000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 25, 26, 28, 30, 31, 33, 39, 40, 41, 42, 43, 44, 45, 49, 51, 52, 53, 55, 58, 59, 60, 61, 68, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [23, 17, 27, 14, 43, 42, 15], ⟨237, true, (79973/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [1, 62, 19, 28, 83, 6, 42], ⟨36, true, (242099/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [2, 63, 20, 29, 45, 1, 79], ⟨236, true, (7439/50000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [3, 64, 21, 30, 71, 4, 43], ⟨136, true, (228167/1000000)⟩⟩, ⟨.polynomial 57, [13, 85, 79], ⟨24, true, (14549/40000)⟩⟩, ⟨.polynomial 58, [11, 85, 77], ⟨25, true, (92523/250000)⟩⟩, ⟨.polynomial 59, [61, 4, 73], ⟨56, false, (135349/250000)⟩⟩, ⟨.polynomial 60, [62, 12, 87], ⟨357, false, (258157/500000)⟩⟩]
def state23 : List Endpoint := [⟨357, false, (258157/500000)⟩, ⟨56, false, (135349/250000)⟩, ⟨25, true, (92523/250000)⟩, ⟨24, true, (14549/40000)⟩, ⟨136, true, (228167/1000000)⟩, ⟨236, true, (7439/50000)⟩, ⟨36, true, (242099/1000000)⟩, ⟨237, true, (79973/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 61, [39, 44, 18], ⟨49, true, (46087/125000)⟩⟩, ⟨.polynomial 64, [12, 45, 67], ⟨89, true, (116417/250000)⟩⟩, ⟨.polynomial 65, [7, 83, 77], ⟨235, true, (16739/50000)⟩⟩, ⟨.polynomial 67, [39, 76, 25], ⟨145, true, (43921/125000)⟩⟩, ⟨.polynomial 68, [47, 19, 46], ⟨148, true, (414219/1000000)⟩⟩, ⟨.polynomial 1, [78, 23, 29], ⟨149, true, (21807/62500)⟩⟩, ⟨.polynomial 69, [78, 21, 75], ⟨478, true, (7939/25000)⟩⟩, ⟨.polynomial 72, [42, 33, 76], ⟨578, true, (313911/1000000)⟩⟩]
def state24 : List Endpoint := [⟨578, true, (313911/1000000)⟩, ⟨478, true, (7939/25000)⟩, ⟨149, true, (21807/62500)⟩, ⟨148, true, (414219/1000000)⟩, ⟨145, true, (43921/125000)⟩, ⟨235, true, (16739/50000)⟩, ⟨89, true, (116417/250000)⟩, ⟨49, true, (46087/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 73, [34, 49, 75], ⟨589, true, (45727/125000)⟩⟩, ⟨.polynomial 74, [34, 33, 77], ⟨169, true, (82517/250000)⟩⟩, ⟨.polynomial 75, [55, 34, 76], ⟨189, true, (104523/250000)⟩⟩, ⟨.polynomial 5, [103, 98, 13, 60, 74], ⟨28, true, (22987/200000)⟩⟩, ⟨.polynomial 6, [103, 99, 0, 58, 76], ⟨18, true, (1744/15625)⟩⟩, ⟨.polynomial 7, [16, 53, 104, 95, 72], ⟨29, true, (33623/250000)⟩⟩, ⟨.polynomial 8, [106, 90, 44, 11, 77], ⟨123, true, (115089/1000000)⟩⟩, ⟨.polynomial 9, [107, 62, 105, 100, 75], ⟨38, true, (24889/250000)⟩⟩]
def state25 : List Endpoint := [⟨38, true, (24889/250000)⟩, ⟨123, true, (115089/1000000)⟩, ⟨29, true, (33623/250000)⟩, ⟨18, true, (1744/15625)⟩, ⟨28, true, (22987/200000)⟩, ⟨189, true, (104523/250000)⟩, ⟨169, true, (82517/250000)⟩, ⟨589, true, (45727/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 10, [1, 63, 101, 92, 76], ⟨138, true, (102843/1000000)⟩⟩, ⟨.polynomial 76, [95, 0, 94, 93, 46], ⟨358, true, (118587/1000000)⟩⟩, ⟨.polynomial 11, [107, 100, 17, 101, 83], ⟨469, true, (2238/15625)⟩⟩, ⟨.polynomial 77, [65, 11, 107, 90, 80], ⟨157, true, (22501/200000)⟩⟩, ⟨.polynomial 92, [96, 94, 2, 16, 74], ⟨345, true, (126541/1000000)⟩⟩, ⟨.polynomial 14, [112, 15, 107, 105, 78], ⟨14, true, (124951/1000000)⟩⟩, ⟨.polynomial 15, [9, 92, 108, 93, 75], ⟨15, true, (108583/1000000)⟩⟩, ⟨.polynomial 17, [96, 15, 16, 3, 44], ⟨457, true, (78939/500000)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (78939/500000)⟩, ⟨15, true, (108583/1000000)⟩, ⟨14, true, (124951/1000000)⟩, ⟨345, true, (126541/1000000)⟩, ⟨157, true, (22501/200000)⟩, ⟨469, true, (2238/15625)⟩, ⟨358, true, (118587/1000000)⟩, ⟨138, true, (102843/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨457, true, (78939/500000)⟩, ⟨15, true, (108583/1000000)⟩, ⟨14, true, (124951/1000000)⟩, ⟨345, true, (126541/1000000)⟩, ⟨157, true, (22501/200000)⟩, ⟨469, true, (2238/15625)⟩, ⟨358, true, (118587/1000000)⟩, ⟨138, true, (102843/1000000)⟩, ⟨38, true, (24889/250000)⟩, ⟨123, true, (115089/1000000)⟩, ⟨29, true, (33623/250000)⟩, ⟨18, true, (1744/15625)⟩, ⟨189, true, (104523/250000)⟩, ⟨169, true, (82517/250000)⟩, ⟨589, true, (45727/125000)⟩, ⟨478, true, (7939/25000)⟩, ⟨149, true, (21807/62500)⟩, ⟨148, true, (414219/1000000)⟩, ⟨145, true, (43921/125000)⟩, ⟨235, true, (16739/50000)⟩, ⟨89, true, (116417/250000)⟩, ⟨357, false, (258157/500000)⟩, ⟨56, false, (135349/250000)⟩, ⟨25, true, (92523/250000)⟩, ⟨24, true, (14549/40000)⟩, ⟨136, true, (228167/1000000)⟩, ⟨36, true, (242099/1000000)⟩, ⟨347, false, (4671/10000)⟩, ⟨78, true, (33057/125000)⟩, ⟨67, true, (3339/25000)⟩, ⟨468, true, (3289/25000)⟩, ⟨16, true, (104167/1000000)⟩, ⟨26, true, (7109/40000)⟩, ⟨17, true, (24053/250000)⟩, ⟨368, true, (9557/100000)⟩, ⟨167, true, (105823/1000000)⟩, ⟨68, false, (211283/500000)⟩, ⟨269, false, (624479/1000000)⟩, ⟨134, false, (162841/250000)⟩, ⟨359, true, (97263/250000)⟩, ⟨357, true, (301853/1000000)⟩, ⟨269, true, (321869/1000000)⟩, ⟨369, true, (34597/250000)⟩, ⟨367, true, (51547/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 34, 35, 36, 39, 40, 41, 43, 44, 49, 51, 52, 53, 56, 57, 58, 61, 62, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 79, [8, 57, 20, 34, 36], ⟨389, true, (31807/250000)⟩⟩, ⟨.polynomial 20, [72, 59, 69, 6, 38], ⟨479, true, (31171/250000)⟩⟩, ⟨.polynomial 81, [65, 78, 17, 3, 19, 79, 54], ⟨178, true, (99671/500000)⟩⟩, ⟨.polynomial 82, [15, 80, 17, 36, 63, 31, 49], ⟨79, true, (117561/1000000)⟩⟩, ⟨.polynomial 93, [42, 55, 7, 15, 22, 12, 70], ⟨48, false, (751891/1000000)⟩⟩, ⟨.polynomial 22, [7, 70, 36, 8, 83, 71, 58], ⟨146, true, (101933/1000000)⟩⟩, ⟨.polynomial 83, [35, 12, 65, 85, 34, 71, 27], ⟨68, true, (40663/200000)⟩⟩, ⟨.polynomial 24, [64, 73, 19, 72, 20, 13, 55], ⟨168, true, (94667/500000)⟩⟩]
def state27 : List Endpoint := [⟨168, true, (94667/500000)⟩, ⟨68, true, (40663/200000)⟩, ⟨146, true, (101933/1000000)⟩, ⟨48, false, (751891/1000000)⟩, ⟨79, true, (117561/1000000)⟩, ⟨178, true, (99671/500000)⟩, ⟨479, true, (31171/250000)⟩, ⟨389, true, (31807/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 84, [26, 42, 25, 73, 72, 33, 54], ⟨346, true, (55593/500000)⟩⟩, ⟨.polynomial 28, [67, 82, 77, 3, 50, 72, 56], ⟨267, true, (137051/1000000)⟩⟩, ⟨.polynomial 85, [75, 73, 53, 28, 50, 4, 48], ⟨567, true, (3629/31250)⟩⟩, ⟨.polynomial 86, [76, 28, 45, 29, 17, 5, 49], ⟨568, true, (32313/250000)⟩⟩, ⟨.polynomial 87, [77, 28, 54, 30, 51, 6, 50], ⟨569, true, (185351/1000000)⟩⟩, ⟨.polynomial 29, [14, 28, 24, 13, 89, 76, 59], ⟨47, true, (69487/500000)⟩⟩, ⟨.polynomial 94, [16, 2, 45, 78, 92, 75, 65], ⟨146, true, (20623/200000)⟩⟩, ⟨.polynomial 32, [81, 74, 22, 4, 21, 50, 61], ⟨367, true, (106077/1000000)⟩⟩]
def state28 : List Endpoint := [⟨367, true, (106077/1000000)⟩, ⟨146, true, (20623/200000)⟩, ⟨47, true, (69487/500000)⟩, ⟨569, true, (185351/1000000)⟩, ⟨568, true, (32313/250000)⟩, ⟨567, true, (3629/31250)⟩, ⟨267, true, (137051/1000000)⟩, ⟨346, true, (55593/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 33, [82, 73, 23, 3, 22, 29, 62], ⟨369, true, (73121/500000)⟩⟩, ⟨.polynomial 39, [43, 95, 8], ⟨34, true, (89257/200000)⟩⟩, ⟨.polynomial 41, [4, 95, 18], ⟨45, true, (97463/250000)⟩⟩, ⟨.polynomial 42, [97, 12, 49], ⟨48, true, (3423/8000)⟩⟩, ⟨.polynomial 43, [6, 16, 18], ⟨49, true, (381219/1000000)⟩⟩, ⟨.polynomial 44, [98, 50, 10], ⟨56, true, (10709/31250)⟩⟩, ⟨.polynomial 45, [94, 12, 84], ⟨247, true, (323051/1000000)⟩⟩, ⟨.polynomial 46, [13, 91, 81], ⟨269, true, (323051/1000000)⟩⟩]
def state29 : List Endpoint := [⟨269, true, (323051/1000000)⟩, ⟨247, true, (323051/1000000)⟩, ⟨56, true, (10709/31250)⟩, ⟨49, true, (381219/1000000)⟩, ⟨48, true, (3423/8000)⟩, ⟨45, true, (97463/250000)⟩, ⟨34, true, (89257/200000)⟩, ⟨369, true, (73121/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 91, [15, 49, 9], ⟨134, true, (110617/250000)⟩⟩, ⟨.polynomial 47, [90, 9, 14], ⟨357, true, (63041/200000)⟩⟩, ⟨.polynomial 48, [91, 9, 13], ⟨359, true, (424593/1000000)⟩⟩, ⟨.polynomial 49, [27, 90, 31], ⟨145, true, (363383/1000000)⟩⟩, ⟨.polynomial 50, [13, 58, 20], ⟨148, true, (424009/1000000)⟩⟩, ⟨.polynomial 51, [33, 18, 64], ⟨156, true, (41807/125000)⟩⟩, ⟨.polynomial 52, [76, 18, 22], ⟨156, false, (65093/125000)⟩⟩, ⟨.polynomial 53, [20, 19, 90], ⟨578, true, (16919/50000)⟩⟩]
def state30 : List Endpoint := [⟨578, true, (16919/50000)⟩, ⟨156, false, (65093/125000)⟩, ⟨156, true, (41807/125000)⟩, ⟨148, true, (424009/1000000)⟩, ⟨145, true, (363383/1000000)⟩, ⟨359, true, (424593/1000000)⟩, ⟨357, true, (63041/200000)⟩, ⟨134, true, (110617/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 95, [20, 19, 89], ⟨589, true, (407603/1000000)⟩⟩, ⟨.polynomial 54, [34], ⟨13, true, (108583/1000000)⟩⟩, ⟨.polynomial 55, [6], ⟨134, false, (636617/1000000)⟩⟩, ⟨.polynomial 55, [10], ⟨145, false, (139383/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [91, 108, 114, 68, 46, 85], ⟨269, false, (124419/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [92, 109, 115, 69, 16, 108], ⟨469, true, (3623/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [91, 103, 16, 64, 91], ⟨36, false, (440807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,8, true⟩, [92, 104, 17, 65, 50, 46, 85], ⟨168, false, (23129/62500)⟩⟩]
def state31 : List Endpoint := [⟨168, false, (23129/62500)⟩, ⟨36, false, (440807/1000000)⟩, ⟨469, true, (3623/25000)⟩, ⟨269, false, (124419/200000)⟩, ⟨145, false, (139383/250000)⟩, ⟨134, false, (636617/1000000)⟩, ⟨13, true, (108583/1000000)⟩, ⟨589, true, (407603/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [35, 70, 33, 118, 73, 103, 37], ⟨167, true, (21343/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [63, 30, 70, 118, 116, 101, 54], ⟨179, true, (133723/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [93, 30, 35, 20, 123, 61, 116], ⟨236, true, (37271/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [94, 11, 71, 120, 94], ⟨78, false, (89023/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [95, 12, 72, 121, 97, 50], ⟨357, false, (63307/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [96, 13, 73, 122, 26, 109], ⟨457, true, (80187/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [97, 14, 74, 123, 47, 107], ⟨157, true, (28889/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [98, 15, 75, 124, 58, 93], ⟨178, false, (383151/1000000)⟩⟩]
def state32 : List Endpoint := [⟨178, false, (383151/1000000)⟩, ⟨157, true, (28889/250000)⟩, ⟨457, true, (80187/500000)⟩, ⟨357, false, (63307/125000)⟩, ⟨78, false, (89023/200000)⟩, ⟨236, true, (37271/250000)⟩, ⟨179, true, (133723/1000000)⟩, ⟨167, true, (21343/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨178, false, (383151/1000000)⟩, ⟨157, true, (28889/250000)⟩, ⟨457, true, (80187/500000)⟩, ⟨357, false, (63307/125000)⟩, ⟨78, false, (89023/200000)⟩, ⟨236, true, (37271/250000)⟩, ⟨179, true, (133723/1000000)⟩, ⟨167, true, (21343/200000)⟩, ⟨168, false, (23129/62500)⟩, ⟨36, false, (440807/1000000)⟩, ⟨469, true, (3623/25000)⟩, ⟨269, false, (124419/200000)⟩, ⟨145, false, (139383/250000)⟩, ⟨134, false, (636617/1000000)⟩, ⟨13, true, (108583/1000000)⟩, ⟨589, true, (407603/1000000)⟩, ⟨578, true, (16919/50000)⟩, ⟨156, false, (65093/125000)⟩, ⟨156, true, (41807/125000)⟩, ⟨148, true, (424009/1000000)⟩, ⟨359, true, (424593/1000000)⟩, ⟨357, true, (63041/200000)⟩, ⟨134, true, (110617/250000)⟩, ⟨269, true, (323051/1000000)⟩, ⟨247, true, (323051/1000000)⟩, ⟨56, true, (10709/31250)⟩, ⟨48, true, (3423/8000)⟩, ⟨34, true, (89257/200000)⟩, ⟨367, true, (106077/1000000)⟩, ⟨146, true, (20623/200000)⟩, ⟨568, true, (32313/250000)⟩, ⟨567, true, (3629/31250)⟩, ⟨267, true, (137051/1000000)⟩, ⟨346, true, (55593/500000)⟩, ⟨168, true, (94667/500000)⟩, ⟨79, true, (117561/1000000)⟩, ⟨479, true, (31171/250000)⟩, ⟨389, true, (31807/250000)⟩, ⟨15, true, (108583/1000000)⟩, ⟨14, true, (124951/1000000)⟩, ⟨345, true, (126541/1000000)⟩, ⟨358, true, (118587/1000000)⟩, ⟨138, true, (102843/1000000)⟩, ⟨38, true, (24889/250000)⟩, ⟨123, true, (115089/1000000)⟩, ⟨18, true, (1744/15625)⟩, ⟨478, true, (7939/25000)⟩, ⟨235, true, (16739/50000)⟩, ⟨25, true, (92523/250000)⟩, ⟨24, true, (14549/40000)⟩, ⟨136, true, (228167/1000000)⟩, ⟨347, false, (4671/10000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 30, 32, 33, 36, 37, 38, 39, 40, 44, 46, 47, 49, 50, 51, 54, 55, 56, 57, 59, 63, 67, 71, 72, 73, 75, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 10, 23, 79, 81, 74, 37], ⟨368, true, (96631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 37, 76, 25, 88, 40, 83], ⟨17, true, (9639/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [13, 67, 77, 34, 80, 12], ⟨479, true, (62707/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 32, 53, 36, 91, 52, 90], ⟨26, true, (190029/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [55, 73, 32, 37, 18, 43, 2], ⟨16, true, (105303/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 36, 33, 77, 79, 76, 51], ⟨468, true, (26847/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [18, 7, 76, 8, 55, 54, 93], ⟨27, true, (48833/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [19, 8, 77, 9, 34, 93, 21], ⟨37, true, (276227/1000000)⟩⟩]
def state33 : List Endpoint := [⟨37, true, (276227/1000000)⟩, ⟨27, true, (48833/250000)⟩, ⟨468, true, (26847/200000)⟩, ⟨16, true, (105303/1000000)⟩, ⟨26, true, (190029/1000000)⟩, ⟨479, true, (62707/500000)⟩, ⟨17, true, (9639/100000)⟩, ⟨368, true, (96631/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [20, 9, 78, 10, 93, 33, 3], ⟨67, true, (34547/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [21, 10, 79, 11, 35, 92, 54], ⟨78, true, (27431/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [22, 11, 80, 12, 62, 23], ⟨347, false, (449521/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [23, 12, 81, 13, 33, 84], ⟨137, true, (207471/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [24, 13, 82, 14, 83, 66], ⟨578, false, (506087/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [25, 14, 83, 15, 32, 81], ⟨178, true, (40729/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [31, 21, 45, 15, 61, 58, 19], ⟨237, true, (167653/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [69, 49, 45, 33, 53, 74], ⟨56, false, (527081/1000000)⟩⟩]
def state34 : List Endpoint := [⟨56, false, (527081/1000000)⟩, ⟨237, true, (167653/1000000)⟩, ⟨178, true, (40729/200000)⟩, ⟨578, false, (506087/1000000)⟩, ⟨137, true, (207471/1000000)⟩, ⟨347, false, (449521/1000000)⟩, ⟨78, true, (27431/100000)⟩, ⟨67, true, (34547/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 82, 46, 47, 102, 8, 59], ⟨36, true, (253913/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [4, 83, 47, 48, 64, 2, 98], ⟨236, true, (9781/62500)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [5, 84, 48, 49, 91, 6, 60], ⟨136, true, (238197/1000000)⟩⟩, ⟨.polynomial 57, [15, 104, 98], ⟨24, true, (376029/1000000)⟩⟩, ⟨.polynomial 58, [13, 104, 96], ⟨25, true, (95333/250000)⟩⟩, ⟨.polynomial 62, [105, 12, 52], ⟨56, true, (86829/250000)⟩⟩, ⟨.polynomial 63, [81, 0, 52], ⟨68, false, (399927/1000000)⟩⟩, ⟨.polynomial 96, [107, 13, 39], ⟨58, true, (70569/100000)⟩⟩]
def state35 : List Endpoint := [⟨58, true, (70569/100000)⟩, ⟨68, false, (399927/1000000)⟩, ⟨56, true, (86829/250000)⟩, ⟨25, true, (95333/250000)⟩, ⟨24, true, (376029/1000000)⟩, ⟨136, true, (238197/1000000)⟩, ⟨236, true, (9781/62500)⟩, ⟨36, true, (253913/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨58, true, (70569/100000)⟩, ⟨68, false, (399927/1000000)⟩, ⟨56, true, (86829/250000)⟩, ⟨25, true, (95333/250000)⟩, ⟨24, true, (376029/1000000)⟩, ⟨136, true, (238197/1000000)⟩, ⟨236, true, (9781/62500)⟩, ⟨36, true, (253913/1000000)⟩, ⟨56, false, (527081/1000000)⟩, ⟨178, true, (40729/200000)⟩, ⟨578, false, (506087/1000000)⟩, ⟨347, false, (449521/1000000)⟩, ⟨78, true, (27431/100000)⟩, ⟨67, true, (34547/250000)⟩, ⟨468, true, (26847/200000)⟩, ⟨16, true, (105303/1000000)⟩, ⟨26, true, (190029/1000000)⟩, ⟨479, true, (62707/500000)⟩, ⟨17, true, (9639/100000)⟩, ⟨368, true, (96631/1000000)⟩, ⟨178, false, (383151/1000000)⟩, ⟨157, true, (28889/250000)⟩, ⟨457, true, (80187/500000)⟩, ⟨357, false, (63307/125000)⟩, ⟨78, false, (89023/200000)⟩, ⟨179, true, (133723/1000000)⟩, ⟨167, true, (21343/200000)⟩, ⟨168, false, (23129/62500)⟩, ⟨36, false, (440807/1000000)⟩, ⟨145, false, (139383/250000)⟩, ⟨134, false, (636617/1000000)⟩, ⟨13, true, (108583/1000000)⟩, ⟨589, true, (407603/1000000)⟩, ⟨578, true, (16919/50000)⟩, ⟨359, true, (424593/1000000)⟩, ⟨357, true, (63041/200000)⟩, ⟨269, true, (323051/1000000)⟩, ⟨367, true, (106077/1000000)⟩, ⟨146, true, (20623/200000)⟩, ⟨168, true, (94667/500000)⟩, ⟨79, true, (117561/1000000)⟩, ⟨15, true, (108583/1000000)⟩, ⟨345, true, (126541/1000000)⟩, ⟨358, true, (118587/1000000)⟩, ⟨38, true, (24889/250000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 36, 37, 38, 39, 40, 44, 45, 47, 52, 53, 58, 59, 62, 64, 65, 67, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 64, [12, 40, 56], ⟨89, true, (484871/1000000)⟩⟩, ⟨.polynomial 65, [7, 71, 66], ⟨235, true, (10703/31250)⟩⟩, ⟨.polynomial 67, [24, 65, 23], ⟨145, true, (36893/100000)⟩⟩, ⟨.polynomial 68, [41, 17, 42], ⟨148, true, (106671/250000)⟩⟩, ⟨.polynomial 1, [67, 21, 29], ⟨149, true, (352137/1000000)⟩⟩, ⟨.polynomial 69, [67, 19, 64], ⟨478, true, (64047/200000)⟩⟩, ⟨.polynomial 74, [32, 31, 64], ⟨169, true, (166719/500000)⟩⟩, ⟨.polynomial 75, [16, 32, 63], ⟨189, true, (13449/31250)⟩⟩]
def state36 : List Endpoint := [⟨189, true, (13449/31250)⟩, ⟨169, true, (166719/500000)⟩, ⟨478, true, (64047/200000)⟩, ⟨149, true, (352137/1000000)⟩, ⟨148, true, (106671/250000)⟩, ⟨145, true, (36893/100000)⟩, ⟨235, true, (10703/31250)⟩, ⟨89, true, (484871/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 5, [88, 8, 11, 52, 61], ⟨28, true, (11819/100000)⟩⟩, ⟨.polynomial 6, [88, 9, 0, 50, 63], ⟨18, true, (113713/1000000)⟩⟩, ⟨.polynomial 8, [90, 76, 41, 8, 63], ⟨123, true, (58033/500000)⟩⟩, ⟨.polynomial 9, [91, 54, 89, 85, 62], ⟨38, true, (2509/25000)⟩⟩, ⟨.polynomial 10, [1, 55, 86, 78, 63], ⟨138, true, (103993/1000000)⟩⟩, ⟨.polynomial 76, [55, 0, 80, 79, 43], ⟨358, true, (122053/1000000)⟩⟩, ⟨.polynomial 92, [80, 78, 0, 11, 61], ⟨345, true, (26109/200000)⟩⟩, ⟨.polynomial 97, [33, 11, 5, 78, 35], ⟨14, true, (67471/500000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (67471/500000)⟩, ⟨345, true, (26109/200000)⟩, ⟨358, true, (122053/1000000)⟩, ⟨138, true, (103993/1000000)⟩, ⟨38, true, (2509/25000)⟩, ⟨123, true, (58033/500000)⟩, ⟨18, true, (113713/1000000)⟩, ⟨28, true, (11819/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 15, [6, 76, 91, 77, 62], ⟨15, true, (21773/200000)⟩⟩, ⟨.polynomial 98, [80, 78, 13, 38, 46], ⟨178, true, (204199/1000000)⟩⟩, ⟨.polynomial 99, [23, 75, 37, 11, 45], ⟨369, true, (9183/62500)⟩⟩, ⟨.polynomial 100, [37, 13, 31, 82, 39], ⟨47, true, (147143/1000000)⟩⟩, ⟨.polynomial 101, [96, 2, 38, 53, 44], ⟨157, true, (5797/50000)⟩⟩, ⟨.polynomial 17, [84, 54, 15, 0, 41], ⟨457, true, (89517/500000)⟩⟩, ⟨.polynomial 102, [85, 78, 16, 47, 42], ⟨479, true, (67169/500000)⟩⟩, ⟨.polynomial 79, [11, 80, 22, 42, 24], ⟨389, true, (140493/1000000)⟩⟩]
def state38 : List Endpoint := [⟨389, true, (140493/1000000)⟩, ⟨479, true, (67169/500000)⟩, ⟨457, true, (89517/500000)⟩, ⟨157, true, (5797/50000)⟩, ⟨47, true, (147143/1000000)⟩, ⟨369, true, (9183/62500)⟩, ⟨178, true, (204199/1000000)⟩, ⟨15, true, (21773/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 82, [16, 100, 56, 42, 84, 36, 71], ⟨79, true, (12489/100000)⟩⟩, ⟨.polynomial 93, [55, 77, 10, 15, 22, 13, 91], ⟨48, false, (729281/1000000)⟩⟩, ⟨.polynomial 22, [10, 91, 41, 11, 103, 92, 79], ⟨146, true, (51819/500000)⟩⟩, ⟨.polynomial 83, [40, 13, 86, 105, 39, 92, 50], ⟨68, true, (26389/125000)⟩⟩, ⟨.polynomial 24, [85, 94, 20, 93, 21, 14, 77], ⟨168, true, (38583/200000)⟩⟩, ⟨.polynomial 84, [26, 48, 25, 94, 93, 34, 76], ⟨346, true, (23229/200000)⟩⟩, ⟨.polynomial 28, [88, 103, 98, 3, 66, 93, 78], ⟨267, true, (68759/500000)⟩⟩, ⟨.polynomial 85, [96, 94, 68, 28, 66, 4, 61], ⟨567, true, (126373/1000000)⟩⟩]
def state39 : List Endpoint := [⟨567, true, (126373/1000000)⟩, ⟨267, true, (68759/500000)⟩, ⟨346, true, (23229/200000)⟩, ⟨168, true, (38583/200000)⟩, ⟨68, true, (26389/125000)⟩, ⟨146, true, (51819/500000)⟩, ⟨48, false, (729281/1000000)⟩, ⟨79, true, (12489/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 86, [97, 28, 51, 29, 18, 5, 62], ⟨568, true, (691/5000)⟩⟩, ⟨.polynomial 87, [98, 28, 14, 30, 67, 6, 63], ⟨569, true, (20571/100000)⟩⟩, ⟨.polynomial 94, [18, 1, 49, 98, 111, 95, 86], ⟨146, true, (53043/500000)⟩⟩, ⟨.polynomial 32, [101, 94, 22, 3, 21, 61, 82], ⟨367, true, (13509/125000)⟩⟩, ⟨.polynomial 103, [64, 46, 114, 95, 101, 48, 38], ⟨378, false, (76607/200000)⟩⟩, ⟨.polynomial 39, [44, 114, 7], ⟨34, true, (231529/500000)⟩⟩, ⟨.polynomial 104, [45, 40, 103], ⟨35, true, (694229/1000000)⟩⟩, ⟨.polynomial 41, [19, 115, 17], ⟨45, true, (419177/1000000)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (419177/1000000)⟩, ⟨35, true, (694229/1000000)⟩, ⟨34, true, (231529/500000)⟩, ⟨378, false, (76607/200000)⟩, ⟨367, true, (13509/125000)⟩, ⟨146, true, (53043/500000)⟩, ⟨569, true, (20571/100000)⟩, ⟨568, true, (691/5000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨45, true, (419177/1000000)⟩, ⟨35, true, (694229/1000000)⟩, ⟨34, true, (231529/500000)⟩, ⟨378, false, (76607/200000)⟩, ⟨367, true, (13509/125000)⟩, ⟨146, true, (53043/500000)⟩, ⟨569, true, (20571/100000)⟩, ⟨568, true, (691/5000)⟩, ⟨567, true, (126373/1000000)⟩, ⟨267, true, (68759/500000)⟩, ⟨346, true, (23229/200000)⟩, ⟨168, true, (38583/200000)⟩, ⟨68, true, (26389/125000)⟩, ⟨48, false, (729281/1000000)⟩, ⟨79, true, (12489/100000)⟩, ⟨389, true, (140493/1000000)⟩, ⟨479, true, (67169/500000)⟩, ⟨457, true, (89517/500000)⟩, ⟨157, true, (5797/50000)⟩, ⟨47, true, (147143/1000000)⟩, ⟨178, true, (204199/1000000)⟩, ⟨15, true, (21773/200000)⟩, ⟨14, true, (67471/500000)⟩, ⟨345, true, (26109/200000)⟩, ⟨358, true, (122053/1000000)⟩, ⟨138, true, (103993/1000000)⟩, ⟨38, true, (2509/25000)⟩, ⟨123, true, (58033/500000)⟩, ⟨18, true, (113713/1000000)⟩, ⟨169, true, (166719/500000)⟩, ⟨478, true, (64047/200000)⟩, ⟨235, true, (10703/31250)⟩, ⟨25, true, (95333/250000)⟩, ⟨24, true, (376029/1000000)⟩, ⟨136, true, (238197/1000000)⟩, ⟨236, true, (9781/62500)⟩, ⟨56, false, (527081/1000000)⟩, ⟨347, false, (449521/1000000)⟩, ⟨78, true, (27431/100000)⟩, ⟨67, true, (34547/250000)⟩, ⟨468, true, (26847/200000)⟩, ⟨26, true, (190029/1000000)⟩, ⟨17, true, (9639/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 38, 43, 44, 45, 46, 48, 51, 52, 53, 54, 56, 58, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 42, [74, 12, 40], ⟨48, true, (438347/1000000)⟩⟩, ⟨.polynomial 43, [20, 15, 17], ⟨49, true, (406371/1000000)⟩⟩, ⟨.polynomial 44, [75, 41, 10], ⟨56, true, (357561/1000000)⟩⟩, ⟨.polynomial 105, [0, 15, 10], ⟨58, true, (706873/1000000)⟩⟩, ⟨.polynomial 45, [73, 13, 63], ⟨247, true, (161759/500000)⟩⟩, ⟨.polynomial 46, [14, 70, 60], ⟨269, true, (161759/500000)⟩⟩, ⟨.polynomial 91, [16, 40, 11], ⟨134, true, (115107/250000)⟩⟩, ⟨.polynomial 106, [17, 11, 66], ⟨347, true, (317217/1000000)⟩⟩]
def state41 : List Endpoint := [⟨347, true, (317217/1000000)⟩, ⟨134, true, (115107/250000)⟩, ⟨269, true, (161759/500000)⟩, ⟨247, true, (161759/500000)⟩, ⟨58, true, (706873/1000000)⟩, ⟨56, true, (357561/1000000)⟩, ⟨49, true, (406371/1000000)⟩, ⟨48, true, (438347/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 47, [70, 12, 16], ⟨357, true, (65489/200000)⟩⟩, ⟨.polynomial 49, [26, 69, 27], ⟨145, true, (193987/500000)⟩⟩, ⟨.polynomial 52, [55, 17, 21], ⟨156, false, (101643/200000)⟩⟩, ⟨.polynomial 53, [19, 18, 67], ⟨578, true, (357573/1000000)⟩⟩, ⟨.polynomial 95, [19, 18, 66], ⟨589, true, (43691/100000)⟩⟩, ⟨.polynomial 54, [34], ⟨13, true, (21773/200000)⟩⟩, ⟨.polynomial 55, [4], ⟨134, false, (306013/500000)⟩⟩, ⟨.polynomial 55, [8], ⟨145, false, (134893/250000)⟩⟩]
def state42 : List Endpoint := [⟨145, false, (134893/250000)⟩, ⟨134, false, (306013/500000)⟩, ⟨13, true, (21773/200000)⟩, ⟨589, true, (43691/100000)⟩, ⟨578, true, (357573/1000000)⟩, ⟨156, false, (101643/200000)⟩, ⟨145, true, (193987/500000)⟩, ⟨357, true, (65489/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [68, 85, 90, 57, 14, 84], ⟨469, true, (14831/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [30, 57, 29, 91, 59, 77, 37], ⟨167, true, (26951/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [54, 26, 57, 91, 90, 75, 47], ⟨179, true, (135423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [68, 7, 57, 92, 68], ⟨78, false, (212961/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [69, 8, 58, 93, 70, 44], ⟨357, false, (248117/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [70, 9, 59, 94, 21, 82], ⟨457, true, (90437/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [71, 10, 60, 95, 43, 80], ⟨157, true, (3689/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [72, 11, 61, 96, 51, 68], ⟨178, false, (5648/15625)⟩⟩]
def state43 : List Endpoint := [⟨178, false, (5648/15625)⟩, ⟨157, true, (3689/31250)⟩, ⟨457, true, (90437/500000)⟩, ⟨357, false, (248117/500000)⟩, ⟨78, false, (212961/500000)⟩, ⟨179, true, (135423/1000000)⟩, ⟨167, true, (26951/250000)⟩, ⟨469, true, (14831/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 7, 18, 93, 95, 88, 39], ⟨368, true, (98039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [72, 41, 90, 20, 100, 47, 97], ⟨17, true, (1949/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 42, 91, 21, 97, 90, 41], ⟨378, true, (110529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [64, 86, 31, 37, 13, 49, 1], ⟨16, true, (4353/40000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [7, 36, 32, 90, 92, 89, 58], ⟨468, true, (67793/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [13, 6, 89, 7, 62, 61, 104], ⟨27, true, (204617/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 7, 90, 8, 32, 31, 16], ⟨37, true, (17953/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [15, 8, 91, 9, 105, 28, 3], ⟨67, true, (4497/31250)⟩⟩]
def state44 : List Endpoint := [⟨67, true, (4497/31250)⟩, ⟨37, true, (17953/62500)⟩, ⟨27, true, (204617/1000000)⟩, ⟨468, true, (67793/500000)⟩, ⟨16, true, (4353/40000)⟩, ⟨378, true, (110529/1000000)⟩, ⟨17, true, (1949/20000)⟩, ⟨368, true, (98039/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [16, 9, 92, 10, 31, 28, 60], ⟨78, true, (286973/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [17, 10, 93, 11, 76, 18], ⟨347, false, (425381/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [18, 11, 94, 12, 27, 97], ⟨137, true, (220349/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [19, 12, 95, 13, 19], ⟨457, false, (82131/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [20, 13, 96, 14, 97, 81], ⟨578, false, (7667/15625)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [26, 19, 45, 14, 68, 64, 72], ⟨237, true, (10843/62500)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [1, 94, 45, 46, 39, 7, 64], ⟨36, true, (16597/62500)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [2, 95, 46, 47, 70, 1, 110], ⟨236, true, (32591/200000)⟩⟩]
def state45 : List Endpoint := [⟨236, true, (32591/200000)⟩, ⟨36, true, (16597/62500)⟩, ⟨237, true, (10843/62500)⟩, ⟨578, false, (7667/15625)⟩, ⟨457, false, (82131/250000)⟩, ⟨137, true, (220349/1000000)⟩, ⟨347, false, (425381/1000000)⟩, ⟨78, true, (286973/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨236, true, (32591/200000)⟩, ⟨36, true, (16597/62500)⟩, ⟨237, true, (10843/62500)⟩, ⟨578, false, (7667/15625)⟩, ⟨457, false, (82131/250000)⟩, ⟨137, true, (220349/1000000)⟩, ⟨347, false, (425381/1000000)⟩, ⟨78, true, (286973/1000000)⟩, ⟨67, true, (4497/31250)⟩, ⟨27, true, (204617/1000000)⟩, ⟨468, true, (67793/500000)⟩, ⟨16, true, (4353/40000)⟩, ⟨378, true, (110529/1000000)⟩, ⟨17, true, (1949/20000)⟩, ⟨368, true, (98039/1000000)⟩, ⟨178, false, (5648/15625)⟩, ⟨157, true, (3689/31250)⟩, ⟨457, true, (90437/500000)⟩, ⟨78, false, (212961/500000)⟩, ⟨179, true, (135423/1000000)⟩, ⟨167, true, (26951/250000)⟩, ⟨145, false, (134893/250000)⟩, ⟨134, false, (306013/500000)⟩, ⟨589, true, (43691/100000)⟩, ⟨578, true, (357573/1000000)⟩, ⟨357, true, (65489/200000)⟩, ⟨347, true, (317217/1000000)⟩, ⟨269, true, (161759/500000)⟩, ⟨247, true, (161759/500000)⟩, ⟨56, true, (357561/1000000)⟩, ⟨378, false, (76607/200000)⟩, ⟨367, true, (13509/125000)⟩, ⟨146, true, (53043/500000)⟩, ⟨568, true, (691/5000)⟩, ⟨567, true, (126373/1000000)⟩, ⟨346, true, (23229/200000)⟩, ⟨168, true, (38583/200000)⟩, ⟨79, true, (12489/100000)⟩, ⟨479, true, (67169/500000)⟩, ⟨47, true, (147143/1000000)⟩, ⟨15, true, (21773/200000)⟩, ⟨345, true, (26109/200000)⟩, ⟨358, true, (122053/1000000)⟩, ⟨138, true, (103993/1000000)⟩, ⟨38, true, (2509/25000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 27, 28, 31, 32, 34, 35, 37, 43, 44, 45, 47, 48, 50, 51, 54, 56, 59, 61, 63, 64, 65, 66, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [3, 56, 33, 34, 63, 5, 43], ⟨136, true, (62147/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 5,8, false⟩, [4, 57, 34, 35, 4], ⟨568, false, (54263/200000)⟩⟩, ⟨.polynomial 58, [11, 74, 68], ⟨25, true, (390617/1000000)⟩⟩, ⟨.polynomial 107, [4, 76, 38], ⟨34, true, (474697/1000000)⟩⟩, ⟨.polynomial 59, [5, 33, 66], ⟨35, true, (716113/1000000)⟩⟩, ⟨.polynomial 108, [44, 77, 22], ⟨45, true, (421017/1000000)⟩⟩, ⟨.polynomial 62, [78, 14, 40], ⟨56, true, (363277/1000000)⟩⟩, ⟨.polynomial 63, [57, 0, 40], ⟨68, false, (187509/500000)⟩⟩]
def state46 : List Endpoint := [⟨68, false, (187509/500000)⟩, ⟨56, true, (363277/1000000)⟩, ⟨45, true, (421017/1000000)⟩, ⟨35, true, (716113/1000000)⟩, ⟨34, true, (474697/1000000)⟩, ⟨25, true, (390617/1000000)⟩, ⟨568, false, (54263/200000)⟩, ⟨136, true, (62147/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 96, [80, 15, 32], ⟨58, true, (368773/500000)⟩⟩, ⟨.polynomial 64, [16, 46, 62], ⟨89, true, (504863/1000000)⟩⟩, ⟨.polynomial 65, [10, 77, 72], ⟨235, true, (69791/200000)⟩⟩, ⟨.polynomial 109, [46, 10, 43], ⟨134, true, (470819/1000000)⟩⟩, ⟨.polynomial 110, [18, 43, 71], ⟨346, false, (224309/1000000)⟩⟩, ⟨.polynomial 67, [30, 73, 29], ⟨145, true, (195961/500000)⟩⟩, ⟨.polynomial 68, [46, 24, 50], ⟨148, true, (434587/1000000)⟩⟩, ⟨.polynomial 1, [75, 53, 34], ⟨149, true, (362761/1000000)⟩⟩]
def state47 : List Endpoint := [⟨149, true, (362761/1000000)⟩, ⟨148, true, (434587/1000000)⟩, ⟨145, true, (195961/500000)⟩, ⟨346, false, (224309/1000000)⟩, ⟨134, true, (470819/1000000)⟩, ⟨235, true, (69791/200000)⟩, ⟨89, true, (504863/1000000)⟩, ⟨58, true, (368773/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 69, [75, 26, 72], ⟨478, true, (160793/500000)⟩⟩, ⟨.polynomial 71, [33, 51, 37], ⟨156, true, (14089/40000)⟩⟩, ⟨.polynomial 74, [38, 37, 73], ⟨169, true, (336227/1000000)⟩⟩, ⟨.polynomial 4, [94, 59, 93, 14, 71], ⟨13, true, (13899/125000)⟩⟩, ⟨.polynomial 5, [95, 11, 17, 64, 71], ⟨28, true, (122983/1000000)⟩⟩, ⟨.polynomial 6, [95, 12, 0, 61, 73], ⟨18, true, (29703/250000)⟩⟩, ⟨.polynomial 8, [97, 85, 2, 11, 73], ⟨123, true, (7369/62500)⟩⟩, ⟨.polynomial 9, [98, 65, 18, 93, 72], ⟨38, true, (647/6250)⟩⟩]
def state48 : List Endpoint := [⟨38, true, (647/6250)⟩, ⟨123, true, (7369/62500)⟩, ⟨18, true, (29703/250000)⟩, ⟨28, true, (122983/1000000)⟩, ⟨13, true, (13899/125000)⟩, ⟨169, true, (336227/1000000)⟩, ⟨156, true, (14089/40000)⟩, ⟨478, true, (160793/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 111, [26, 88, 94, 50, 54], ⟨234, true, (59571/500000)⟩⟩, ⟨.polynomial 10, [2, 67, 95, 88, 74], ⟨138, true, (4193/40000)⟩⟩, ⟨.polynomial 76, [67, 0, 90, 89, 48], ⟨358, true, (25563/200000)⟩⟩, ⟨.polynomial 112, [2, 10, 55, 91, 33], ⟨248, true, (201/1250)⟩⟩, ⟨.polynomial 113, [23, 89, 22, 1, 78], ⟨345, true, (137377/1000000)⟩⟩, ⟨.polynomial 97, [42, 14, 7, 89, 44], ⟨14, true, (147729/1000000)⟩⟩, ⟨.polynomial 15, [8, 87, 101, 88, 75], ⟨15, true, (6847/62500)⟩⟩, ⟨.polynomial 98, [91, 89, 16, 47, 52], ⟨178, true, (26837/125000)⟩⟩]
def state49 : List Endpoint := [⟨178, true, (26837/125000)⟩, ⟨15, true, (6847/62500)⟩, ⟨14, true, (147729/1000000)⟩, ⟨345, true, (137377/1000000)⟩, ⟨248, true, (201/1250)⟩, ⟨358, true, (25563/200000)⟩, ⟨138, true, (4193/40000)⟩, ⟨234, true, (59571/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 114, [25, 88, 40, 65, 24], ⟨567, true, (143119/1000000)⟩⟩, ⟨.polynomial 100, [46, 16, 40, 93, 48], ⟨47, true, (160529/1000000)⟩⟩, ⟨.polynomial 101, [106, 2, 47, 58, 52], ⟨157, true, (12869/100000)⟩⟩, ⟨.polynomial 17, [95, 59, 18, 0, 50], ⟨457, true, (103243/500000)⟩⟩, ⟨.polynomial 17, [96, 60, 19, 1, 40], ⟨178, true, (45439/200000)⟩⟩, ⟨.polynomial 102, [97, 90, 20, 56, 52], ⟨479, true, (144407/1000000)⟩⟩, ⟨.polynomial 79, [14, 92, 28, 52, 30], ⟨389, true, (31531/200000)⟩⟩, ⟨.polynomial 115, [72, 5, 49, 111, 100, 47, 57], ⟨456, true, (113113/1000000)⟩⟩]
def state50 : List Endpoint := [⟨456, true, (113113/1000000)⟩, ⟨389, true, (31531/200000)⟩, ⟨479, true, (144407/1000000)⟩, ⟨178, true, (45439/200000)⟩, ⟨457, true, (103243/500000)⟩, ⟨157, true, (12869/100000)⟩, ⟨47, true, (160529/1000000)⟩, ⟨567, true, (143119/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨456, true, (113113/1000000)⟩, ⟨389, true, (31531/200000)⟩, ⟨479, true, (144407/1000000)⟩, ⟨178, true, (45439/200000)⟩, ⟨457, true, (103243/500000)⟩, ⟨157, true, (12869/100000)⟩, ⟨47, true, (160529/1000000)⟩, ⟨567, true, (143119/1000000)⟩, ⟨15, true, (6847/62500)⟩, ⟨14, true, (147729/1000000)⟩, ⟨345, true, (137377/1000000)⟩, ⟨248, true, (201/1250)⟩, ⟨358, true, (25563/200000)⟩, ⟨138, true, (4193/40000)⟩, ⟨38, true, (647/6250)⟩, ⟨18, true, (29703/250000)⟩, ⟨13, true, (13899/125000)⟩, ⟨169, true, (336227/1000000)⟩, ⟨156, true, (14089/40000)⟩, ⟨478, true, (160793/500000)⟩, ⟨149, true, (362761/1000000)⟩, ⟨148, true, (434587/1000000)⟩, ⟨145, true, (195961/500000)⟩, ⟨346, false, (224309/1000000)⟩, ⟨134, true, (470819/1000000)⟩, ⟨235, true, (69791/200000)⟩, ⟨58, true, (368773/500000)⟩, ⟨56, true, (363277/1000000)⟩, ⟨35, true, (716113/1000000)⟩, ⟨34, true, (474697/1000000)⟩, ⟨568, false, (54263/200000)⟩, ⟨236, true, (32591/200000)⟩, ⟨578, false, (7667/15625)⟩, ⟨457, false, (82131/250000)⟩, ⟨347, false, (425381/1000000)⟩, ⟨67, true, (4497/31250)⟩, ⟨468, true, (67793/500000)⟩, ⟨16, true, (4353/40000)⟩, ⟨378, true, (110529/1000000)⟩, ⟨17, true, (1949/20000)⟩, ⟨368, true, (98039/1000000)⟩, ⟨167, true, (26951/250000)⟩, ⟨145, false, (134893/250000)⟩, ⟨134, false, (306013/500000)⟩, ⟨589, true, (43691/100000)⟩, ⟨578, true, (357573/1000000)⟩, ⟨357, true, (65489/200000)⟩, ⟨269, true, (161759/500000)⟩, ⟨367, true, (13509/125000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 35, 36, 38, 40, 43, 44, 46, 48, 50, 51, 52, 53, 54, 60, 61, 62, 63, 64, 65, 67, 71, 86, 87, 88, 89, 90, 91, 92, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 93, [43, 53, 10, 15, 22, 14, 63], ⟨48, false, (138197/200000)⟩⟩, ⟨.polynomial 22, [10, 63, 38, 11, 73, 64, 55], ⟨146, true, (106367/1000000)⟩⟩, ⟨.polynomial 116, [6, 42, 21, 64, 63, 50, 34], ⟨346, true, (1917/15625)⟩⟩, ⟨.polynomial 26, [31, 63, 49, 12, 74, 27, 45], ⟨37, true, (294229/1000000)⟩⟩, ⟨.polynomial 27, [75, 25, 49, 13, 30, 64, 46], ⟨78, true, (299927/1000000)⟩⟩, ⟨.polynomial 28, [61, 73, 70, 3, 52, 65, 55], ⟨267, true, (69017/500000)⟩⟩, ⟨.polynomial 86, [68, 27, 46, 28, 18, 4, 49], ⟨568, true, (18879/125000)⟩⟩, ⟨.polynomial 117, [81, 43, 76, 79, 21, 74, 30], ⟨28, true, (137693/1000000)⟩⟩]
def state51 : List Endpoint := [⟨28, true, (137693/1000000)⟩, ⟨568, true, (18879/125000)⟩, ⟨267, true, (69017/500000)⟩, ⟨78, true, (299927/1000000)⟩, ⟨37, true, (294229/1000000)⟩, ⟨346, true, (1917/15625)⟩, ⟨146, true, (106367/1000000)⟩, ⟨48, false, (138197/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 118, [72, 74, 19, 70, 77, 8, 38], ⟨234, true, (15721/125000)⟩⟩, ⟨.polynomial 94, [18, 2, 46, 70, 81, 67, 62], ⟨146, true, (110639/1000000)⟩⟩, ⟨.polynomial 119, [0, 54, 27, 71, 30, 3, 59], ⟨469, true, (40031/250000)⟩⟩, ⟨.polynomial 120, [39, 68, 23, 46, 25, 18, 64], ⟨367, true, (113871/1000000)⟩⟩, ⟨.polynomial 121, [41, 69, 18, 52, 8, 48, 46], ⟨68, true, (117281/500000)⟩⟩, ⟨.polynomial 122, [35, 70, 18, 49, 73, 6, 46], ⟨168, true, (206813/1000000)⟩⟩, ⟨.polynomial 103, [42, 71, 76, 9, 41, 52, 46], ⟨36, true, (274399/1000000)⟩⟩, ⟨.polynomial 123, [78, 72, 33, 53, 77, 18, 47], ⟨136, true, (253933/1000000)⟩⟩]
def state52 : List Endpoint := [⟨136, true, (253933/1000000)⟩, ⟨36, true, (274399/1000000)⟩, ⟨168, true, (206813/1000000)⟩, ⟨68, true, (117281/500000)⟩, ⟨367, true, (113871/1000000)⟩, ⟨469, true, (40031/250000)⟩, ⟨146, true, (110639/1000000)⟩, ⟨234, true, (15721/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 39, [1, 88, 13], ⟨34, true, (490087/1000000)⟩⟩, ⟨.polynomial 104, [2, 44, 79], ⟨35, true, (182669/250000)⟩⟩, ⟨.polynomial 41, [24, 89, 22], ⟨45, true, (92003/200000)⟩⟩, ⟨.polynomial 42, [91, 6, 55], ⟨48, true, (115787/250000)⟩⟩, ⟨.polynomial 44, [91, 55, 27], ⟨56, true, (380023/1000000)⟩⟩, ⟨.polynomial 105, [0, 8, 14], ⟨58, true, (765617/1000000)⟩⟩, ⟨.polynomial 45, [89, 16, 81], ⟨247, true, (162017/500000)⟩⟩, ⟨.polynomial 46, [17, 88, 79], ⟨269, true, (162017/500000)⟩⟩]
def state53 : List Endpoint := [⟨269, true, (162017/500000)⟩, ⟨247, true, (162017/500000)⟩, ⟨58, true, (765617/1000000)⟩, ⟨56, true, (380023/1000000)⟩, ⟨48, true, (115787/250000)⟩, ⟨45, true, (92003/200000)⟩, ⟨35, true, (182669/250000)⟩, ⟨34, true, (490087/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨269, true, (162017/500000)⟩, ⟨247, true, (162017/500000)⟩, ⟨58, true, (765617/1000000)⟩, ⟨56, true, (380023/1000000)⟩, ⟨48, true, (115787/250000)⟩, ⟨45, true, (92003/200000)⟩, ⟨35, true, (182669/250000)⟩, ⟨34, true, (490087/1000000)⟩, ⟨136, true, (253933/1000000)⟩, ⟨168, true, (206813/1000000)⟩, ⟨68, true, (117281/500000)⟩, ⟨367, true, (113871/1000000)⟩, ⟨469, true, (40031/250000)⟩, ⟨146, true, (110639/1000000)⟩, ⟨234, true, (15721/125000)⟩, ⟨28, true, (137693/1000000)⟩, ⟨568, true, (18879/125000)⟩, ⟨78, true, (299927/1000000)⟩, ⟨346, true, (1917/15625)⟩, ⟨48, false, (138197/200000)⟩, ⟨389, true, (31531/200000)⟩, ⟨479, true, (144407/1000000)⟩, ⟨178, true, (45439/200000)⟩, ⟨457, true, (103243/500000)⟩, ⟨157, true, (12869/100000)⟩, ⟨47, true, (160529/1000000)⟩, ⟨567, true, (143119/1000000)⟩, ⟨15, true, (6847/62500)⟩, ⟨14, true, (147729/1000000)⟩, ⟨345, true, (137377/1000000)⟩, ⟨358, true, (25563/200000)⟩, ⟨138, true, (4193/40000)⟩, ⟨38, true, (647/6250)⟩, ⟨18, true, (29703/250000)⟩, ⟨13, true, (13899/125000)⟩, ⟨156, true, (14089/40000)⟩, ⟨478, true, (160793/500000)⟩, ⟨235, true, (69791/200000)⟩, ⟨236, true, (32591/200000)⟩, ⟨347, false, (425381/1000000)⟩, ⟨468, true, (67793/500000)⟩, ⟨17, true, (1949/20000)⟩, ⟨167, true, (26951/250000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 42, 43, 49, 55, 58, 60, 63, 65, 73, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 91, [18, 8, 13], ⟨134, true, (24363/50000)⟩⟩, ⟨.polynomial 124, [54, 9, 36], ⟨135, true, (349579/500000)⟩⟩, ⟨.polynomial 49, [25, 53, 26], ⟨145, true, (26761/62500)⟩⟩, ⟨.polynomial 50, [16, 43, 12], ⟨148, true, (226519/500000)⟩⟩, ⟨.polynomial 51, [28, 30, 46], ⟨156, true, (379613/1000000)⟩⟩, ⟨.polynomial 52, [48, 21, 14], ⟨156, false, (96297/200000)⟩⟩, ⟨.polynomial 52, [1, 22, 15], ⟨158, true, (368729/500000)⟩⟩, ⟨.polynomial 53, [33, 23, 56], ⟨578, true, (387151/1000000)⟩⟩]
def state54 : List Endpoint := [⟨578, true, (387151/1000000)⟩, ⟨158, true, (368729/500000)⟩, ⟨156, false, (96297/200000)⟩, ⟨156, true, (379613/1000000)⟩, ⟨148, true, (226519/500000)⟩, ⟨145, true, (26761/62500)⟩, ⟨135, true, (349579/500000)⟩, ⟨134, true, (24363/50000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 125, [22], ⟨123, true, (15721/125000)⟩⟩, ⟨.polynomial 55, [6], ⟨134, false, (35739/62500)⟩⟩, ⟨.polynomial 55, [9], ⟨145, false, (25637/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [30, 51, 21, 72, 52, 62, 33], ⟨167, true, (55967/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [58, 4, 29, 72, 58], ⟨78, false, (49543/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [59, 5, 30, 73, 60, 43], ⟨357, false, (235003/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [60, 6, 31, 74, 19, 66], ⟨457, true, (106529/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [59, 27, 15, 72, 73, 69, 35], ⟨368, true, (4993/50000)⟩⟩]
def state55 : List Endpoint := [⟨368, true, (4993/50000)⟩, ⟨457, true, (106529/500000)⟩, ⟨357, false, (235003/500000)⟩, ⟨78, false, (49543/125000)⟩, ⟨167, true, (55967/500000)⟩, ⟨145, false, (25637/50000)⟩, ⟨134, false, (35739/62500)⟩, ⟨123, true, (15721/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [60, 37, 71, 17, 78, 44, 75], ⟨17, true, (49403/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [7, 30, 25, 35, 7], ⟨136, false, (338497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [57, 68, 29, 36, 52, 46, 1], ⟨16, true, (11461/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [5, 45, 30, 72, 73, 71, 55], ⟨468, true, (13823/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [9, 44, 71, 5, 27, 26, 54], ⟨37, true, (318649/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [10, 45, 72, 6, 82, 24, 2], ⟨67, true, (154039/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [11, 46, 73, 7, 26, 24, 55], ⟨78, true, (322551/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [12, 47, 74, 8, 22, 21], ⟨137, true, (249107/1000000)⟩⟩]
def state56 : List Endpoint := [⟨137, true, (249107/1000000)⟩, ⟨78, true, (322551/1000000)⟩, ⟨67, true, (154039/1000000)⟩, ⟨37, true, (318649/1000000)⟩, ⟨468, true, (13823/100000)⟩, ⟨16, true, (11461/100000)⟩, ⟨136, false, (338497/1000000)⟩, ⟨17, true, (49403/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨137, true, (249107/1000000)⟩, ⟨78, true, (322551/1000000)⟩, ⟨67, true, (154039/1000000)⟩, ⟨37, true, (318649/1000000)⟩, ⟨468, true, (13823/100000)⟩, ⟨136, false, (338497/1000000)⟩, ⟨17, true, (49403/500000)⟩, ⟨368, true, (4993/50000)⟩, ⟨457, true, (106529/500000)⟩, ⟨78, false, (49543/125000)⟩, ⟨167, true, (55967/500000)⟩, ⟨145, false, (25637/50000)⟩, ⟨134, false, (35739/62500)⟩, ⟨123, true, (15721/125000)⟩, ⟨578, true, (387151/1000000)⟩, ⟨158, true, (368729/500000)⟩, ⟨156, false, (96297/200000)⟩, ⟨156, true, (379613/1000000)⟩, ⟨148, true, (226519/500000)⟩, ⟨135, true, (349579/500000)⟩, ⟨58, true, (765617/1000000)⟩, ⟨56, true, (380023/1000000)⟩, ⟨35, true, (182669/250000)⟩, ⟨146, true, (110639/1000000)⟩, ⟨28, true, (137693/1000000)⟩, ⟨568, true, (18879/125000)⟩, ⟨157, true, (12869/100000)⟩, ⟨47, true, (160529/1000000)⟩, ⟨567, true, (143119/1000000)⟩, ⟨15, true, (6847/62500)⟩, ⟨345, true, (137377/1000000)⟩, ⟨358, true, (25563/200000)⟩, ⟨138, true, (4193/40000)⟩, ⟨38, true, (647/6250)⟩, ⟨235, true, (69791/200000)⟩, ⟨236, true, (32591/200000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 27, 30, 37, 39, 40, 48, 49, 50, 51, 53, 54, 55, 56, 61, 62, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 84, 85, 86, 87] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [11, 26, 43, 8, 11], ⟨457, false, (5821/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [12, 27, 44, 9, 45, 37], ⟨578, false, (453093/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [13, 28, 45, 10, 20, 17], ⟨178, true, (30933/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [19, 13, 31, 29, 37, 16, 38], ⟨237, true, (23449/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 1, 18, 30, 49, 9, 11], ⟨367, false, (72033/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [41, 2, 19, 31, 41], ⟨178, false, (323489/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [4, 47, 31, 34, 28, 9, 39], ⟨36, true, (303957/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,7, false⟩, [5, 48, 32, 35, 56, 16], ⟨67, false, (40947/250000)⟩⟩]
def state57 : List Endpoint := [⟨67, false, (40947/250000)⟩, ⟨36, true, (303957/1000000)⟩, ⟨178, false, (323489/1000000)⟩, ⟨367, false, (72033/500000)⟩, ⟨237, true, (23449/125000)⟩, ⟨178, true, (30933/125000)⟩, ⟨578, false, (453093/1000000)⟩, ⟨457, false, (5821/20000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [6, 49, 33, 36, 28, 9], ⟨68, true, (52933/200000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [7, 50, 34, 37, 43, 5, 57], ⟨236, true, (177067/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [8, 51, 35, 38, 29, 10, 42], ⟨136, true, (274909/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [9, 52, 36, 39, 26, 8], ⟨168, true, (3654/15625)⟩⟩, ⟨.polynomial 59, [5, 33, 57], ⟨35, true, (38849/50000)⟩⟩, ⟨.polynomial 126, [63, 4, 17], ⟨48, true, (99179/200000)⟩⟩, ⟨.polynomial 62, [63, 16, 42], ⟨56, true, (195079/500000)⟩⟩, ⟨.polynomial 63, [0, 6, 40], ⟨58, true, (161171/200000)⟩⟩]
def state58 : List Endpoint := [⟨58, true, (161171/200000)⟩, ⟨56, true, (195079/500000)⟩, ⟨48, true, (99179/200000)⟩, ⟨35, true, (38849/50000)⟩, ⟨168, true, (3654/15625)⟩, ⟨136, true, (274909/1000000)⟩, ⟨236, true, (177067/1000000)⟩, ⟨68, true, (52933/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 63, [54, 1, 41], ⟨68, false, (67061/200000)⟩⟩, ⟨.polynomial 65, [7, 64, 62], ⟨235, true, (363067/1000000)⟩⟩, ⟨.polynomial 127, [63, 7, 35], ⟨135, true, (373761/500000)⟩⟩, ⟨.polynomial 68, [42, 23, 7], ⟨148, true, (19309/40000)⟩⟩, ⟨.polynomial 69, [62, 24, 61], ⟨478, true, (32423/100000)⟩⟩, ⟨.polynomial 71, [47, 49, 31], ⟨156, true, (383743/1000000)⟩⟩, ⟨.polynomial 2, [58, 0, 47], ⟨168, false, (60911/200000)⟩⟩, ⟨.polynomial 4, [75, 52, 74, 10, 63], ⟨13, true, (119489/1000000)⟩⟩]
def state59 : List Endpoint := [⟨13, true, (119489/1000000)⟩, ⟨168, false, (60911/200000)⟩, ⟨156, true, (383743/1000000)⟩, ⟨478, true, (32423/100000)⟩, ⟨148, true, (19309/40000)⟩, ⟨135, true, (373761/500000)⟩, ⟨235, true, (363067/1000000)⟩, ⟨68, false, (67061/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨13, true, (119489/1000000)⟩, ⟨168, false, (60911/200000)⟩, ⟨156, true, (383743/1000000)⟩, ⟨478, true, (32423/100000)⟩, ⟨148, true, (19309/40000)⟩, ⟨135, true, (373761/500000)⟩, ⟨235, true, (363067/1000000)⟩, ⟨68, false, (67061/200000)⟩, ⟨58, true, (161171/200000)⟩, ⟨48, true, (99179/200000)⟩, ⟨35, true, (38849/50000)⟩, ⟨168, true, (3654/15625)⟩, ⟨67, false, (40947/250000)⟩, ⟨36, true, (303957/1000000)⟩, ⟨178, false, (323489/1000000)⟩, ⟨367, false, (72033/500000)⟩, ⟨457, false, (5821/20000)⟩, ⟨67, true, (154039/1000000)⟩, ⟨136, false, (338497/1000000)⟩, ⟨17, true, (49403/500000)⟩, ⟨368, true, (4993/50000)⟩, ⟨78, false, (49543/125000)⟩, ⟨167, true, (55967/500000)⟩, ⟨134, false, (35739/62500)⟩, ⟨578, true, (387151/1000000)⟩, ⟨28, true, (137693/1000000)⟩, ⟨47, true, (160529/1000000)⟩, ⟨15, true, (6847/62500)⟩, ⟨345, true, (137377/1000000)⟩, ⟨358, true, (25563/200000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16, 17, 18, 19, 23, 26, 29, 30, 31, 33, 34, 36, 38, 48, 51, 53, 54, 55, 60, 61, 63, 64, 65, 66, 67, 69, 70, 72, 73, 75, 76] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 6, [41, 8, 25, 27, 33], ⟨18, true, (32619/250000)⟩⟩, ⟨.polynomial 128, [27, 0, 10, 20, 22], ⟨14, true, (176469/1000000)⟩⟩, ⟨.polynomial 8, [44, 7, 2, 8, 34], ⟨123, true, (12881/100000)⟩⟩, ⟨.polynomial 9, [45, 32, 13, 42, 34], ⟨38, true, (111749/1000000)⟩⟩, ⟨.polynomial 129, [36, 27, 4, 32, 9], ⟨34, false, (162131/250000)⟩⟩, ⟨.polynomial 130, [15, 43, 1, 33, 0], ⟨358, true, (33773/250000)⟩⟩, ⟨.polynomial 10, [3, 0, 45, 11, 37], ⟨138, true, (57717/500000)⟩⟩, ⟨.polynomial 131, [7, 11, 5, 0, 30], ⟨18, true, (68247/500000)⟩⟩]
def state60 : List Endpoint := [⟨18, true, (68247/500000)⟩, ⟨138, true, (57717/500000)⟩, ⟨358, true, (33773/250000)⟩, ⟨34, false, (162131/250000)⟩, ⟨38, true, (111749/1000000)⟩, ⟨123, true, (12881/100000)⟩, ⟨14, true, (176469/1000000)⟩, ⟨18, true, (32619/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 132, [27, 19, 0, 30, 22], ⟨16, true, (59329/500000)⟩⟩, ⟨.polynomial 133, [22, 43, 26, 29, 24], ⟨68, true, (75747/250000)⟩⟩, ⟨.polynomial 134, [1, 44, 0, 32, 22], ⟨168, true, (274439/1000000)⟩⟩, ⟨.polynomial 135, [48, 0, 31, 13, 29], ⟨568, true, (2947/15625)⟩⟩, ⟨.polynomial 136, [14, 46, 0, 34, 13], ⟨567, true, (373/2000)⟩⟩, ⟨.polynomial 137, [25, 29, 53, 48, 0], ⟨47, false, (209231/1000000)⟩⟩, ⟨.polynomial 138, [33, 49, 31, 50, 0], ⟨167, true, (22477/200000)⟩⟩, ⟨.polynomial 139, [55, 0, 34, 2, 27], ⟨157, true, (551/3125)⟩⟩]
def state61 : List Endpoint := [⟨157, true, (551/3125)⟩, ⟨167, true, (22477/200000)⟩, ⟨47, false, (209231/1000000)⟩, ⟨567, true, (373/2000)⟩, ⟨568, true, (2947/15625)⟩, ⟨168, true, (274439/1000000)⟩, ⟨68, true, (75747/250000)⟩, ⟨16, true, (59329/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨157, true, (551/3125)⟩, ⟨568, true, (2947/15625)⟩, ⟨18, true, (68247/500000)⟩, ⟨478, true, (32423/100000)⟩, ⟨68, false, (67061/200000)⟩, ⟨58, true, (161171/200000)⟩, ⟨178, false, (323489/1000000)⟩, ⟨457, false, (5821/20000)⟩, ⟨578, true, (387151/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 4, 8, 19, 23, 24, 30, 32, 40, 46, 50, 52] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 17, [11, 8, 3, 0, 7], ⟨178, true, (5002/15625)⟩⟩, ⟨.polynomial 17, [8, 7, 4, 1, 12], ⟨578, false, (39767/100000)⟩⟩, ⟨.polynomial 140, [7, 1, 4, 10, 11], ⟨78, true, (4629/12500)⟩⟩, ⟨.polynomial 141, [8, 13, 0, 4, 1], ⟨68, true, (72819/200000)⟩⟩]
def state62 : List Endpoint := [⟨68, true, (72819/200000)⟩, ⟨78, true, (4629/12500)⟩, ⟨578, false, (39767/100000)⟩, ⟨178, true, (5002/15625)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  exact false_of_endpoints (index := areaIndex (0,6,8))
    (l := 0) (u := 8) (low := (72819/200000)) (high := (67061/200000))
    hstate62 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hBEP hBFP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmpp
