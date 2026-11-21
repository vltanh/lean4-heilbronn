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

/-! The scalar contradiction of the RE/SH route Rmmmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmpmp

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

def facts : List SFact := [Bracket.fact (5,7,8) true, Bracket.fact (5,3,7) false, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,2,8) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht5 (by rfl)
  let tb14 := (Bracket.fact (6,9,3) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht13 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (5,3,7) false) := by
    apply Bracket.fact_intro (5,3,7) false
    change sarea (W 5) (W 3) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,3,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,3,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,3,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (3,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 4 5 true
          [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (5,3,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,7,8) true) :=
    Plucker.infer_sound (p := ⟨5,0,2,7,8⟩) ht20
      (by decide : Plucker.infer ⟨5,0,2,7,8⟩ tb20 = some (Bracket.fact (5,7,8) true))
  let tb21 := (Bracket.fact (5,7,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨348, false, (5983173/13805000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (21603382025309/151855000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((44601930313/63001000000))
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
    cap_seed hs (4,5,8) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1329069793/2761000000))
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (21603382025309/151855000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-21603382025309/151855000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (-1,[379, 489]), (1,[389, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 8 4 1 7 9
def clause : Clause := [[(-1,[147, 89]), (-1,[179, 48]), (-1,[479, 18]), (1,[149, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(1,[68, 249]), (-1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(1,[168, 249]), (-1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 3 4 6 9
def clause : Clause := [[(-1,[346, 129]), (-1,[469, 123]), (-1,[369, 124]), (1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(1,[367, 149]), (-1,[679, 134]), (-1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(-1,[239, 479]), (-1,[249, 379]), (1,[279, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [[(1,[124, 39]), (-1,[149, 23]), (-1,[129, 34]), (-1,[249, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (-1,[349, 257]), (1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 8 3 4 5 9
def clause : Clause := [[(-1,[345, 789]), (-1,[459, 378]), (-1,[359, 478]), (1,[349, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (-1,[17, 489]), (1,[47, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(-1,[234, 689]), (1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [84, 55, 80, 61, 17], ⟨239, true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [84, 54, 82, 56, 12], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [60, 47, 1, 48, 7], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 3, [78, 58, 75, 59, 20], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [1, 33, 59, 50, 10], ⟨248, true, (56371/500000)⟩⟩, ⟨.polynomial 5, [86, 38, 70, 62, 14], ⟨14, true, (22731/200000)⟩⟩, ⟨.polynomial 6, [4, 39, 71, 61, 19], ⟨129, true, (55607/500000)⟩⟩, ⟨.polynomial 7, [83, 40, 72, 52, 20], ⟨139, true, (62093/500000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (62093/500000)⟩, ⟨129, true, (55607/500000)⟩, ⟨14, true, (22731/200000)⟩, ⟨248, true, (56371/500000)⟩, ⟨469, true, (131143/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 26, 50, 37, 13], ⟨479, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [58, 78, 44, 88, 56, 80, 23], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 10, [45, 78, 40, 81, 44, 79, 24], ⟨178, true, (112813/1000000)⟩⟩, ⟨.polynomial 11, [46, 73, 34, 84, 2, 77, 13], ⟨78, true, (27837/250000)⟩⟩, ⟨.polynomial 12, [91, 68, 56, 95, 82, 9, 24], ⟨36, true, (138411/1000000)⟩⟩, ⟨.polynomial 13, [32, 96, 75, 69, 77, 8, 23], ⟨68, true, (95093/1000000)⟩⟩, ⟨.polynomial 14, [33, 71, 36, 70, 38, 9, 24], ⟨168, true, (110523/1000000)⟩⟩, ⟨.polynomial 15, [63, 8, 11, 74, 58, 72, 21], ⟨126, true, (167933/1000000)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (167933/1000000)⟩, ⟨168, true, (110523/1000000)⟩, ⟨68, true, (95093/1000000)⟩, ⟨36, true, (138411/1000000)⟩, ⟨78, true, (27837/250000)⟩, ⟨178, true, (112813/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨479, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [99, 60, 72, 95, 91, 76, 24], ⟨26, true, (128681/1000000)⟩⟩, ⟨.polynomial 17, [99, 52, 71, 11, 86, 74, 21], ⟨27, true, (132019/1000000)⟩⟩, ⟨.polynomial 18, [38, 75, 69, 54, 70, 53, 20], ⟨267, true, (128681/1000000)⟩⟩, ⟨.polynomial 19, [39, 68, 61, 55, 62, 54, 21], ⟨367, true, (128681/1000000)⟩⟩, ⟨.polynomial 20, [38, 69, 61, 55, 62, 54, 22], ⟨378, true, (79367/500000)⟩⟩, ⟨.polynomial 21, [4, 96, 77], ⟨24, true, (314681/1000000)⟩⟩, ⟨.polynomial 22, [4, 91, 76], ⟨25, true, (318019/1000000)⟩⟩, ⟨.polynomial 23, [10, 98, 71], ⟨34, true, (324411/1000000)⟩⟩]
def state2 : List Endpoint := [⟨34, true, (324411/1000000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨24, true, (314681/1000000)⟩, ⟨378, true, (79367/500000)⟩, ⟨367, true, (128681/1000000)⟩, ⟨267, true, (128681/1000000)⟩, ⟨27, true, (132019/1000000)⟩, ⟨26, true, (128681/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [99, 10, 55], ⟨48, true, (281093/1000000)⟩⟩, ⟨.polynomial 25, [99, 88, 16], ⟨49, true, (317143/1000000)⟩⟩, ⟨.polynomial 26, [14, 89, 44], ⟨89, true, (74337/250000)⟩⟩, ⟨.polynomial 27, [83, 8, 59], ⟨247, true, (314681/1000000)⟩⟩, ⟨.polynomial 28, [76, 8, 60], ⟨347, true, (314681/1000000)⟩⟩, ⟨.polynomial 29, [9, 71, 49], ⟨369, true, (314681/1000000)⟩⟩, ⟨.polynomial 30, [9, 72, 48], ⟨389, true, (172367/500000)⟩⟩, ⟨.polynomial 31, [67, 62, 16], ⟨148, true, (296523/1000000)⟩⟩]
def state3 : List Endpoint := [⟨148, true, (296523/1000000)⟩, ⟨389, true, (172367/500000)⟩, ⟨369, true, (314681/1000000)⟩, ⟨347, true, (314681/1000000)⟩, ⟨247, true, (314681/1000000)⟩, ⟨89, true, (74337/250000)⟩, ⟨49, true, (317143/1000000)⟩, ⟨48, true, (281093/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [67, 23, 55], ⟨149, true, (317143/1000000)⟩⟩, ⟨.polynomial 33, [64, 29, 52], ⟨489, true, (317143/1000000)⟩⟩, ⟨.polynomial 34, [6, 51], ⟨47, true, (3201/31250)⟩⟩, ⟨.polynomial 35, [65, 38], ⟨578, true, (36929/250000)⟩⟩, ⟨.polynomial 36, [33], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 37, [77], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 38, [88], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [56, 95, 114, 22, 55, 53], ⟨56, false, (597/1000)⟩⟩]
def state4 : List Endpoint := [⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨578, true, (36929/250000)⟩, ⟨47, true, (3201/31250)⟩, ⟨489, true, (317143/1000000)⟩, ⟨149, true, (317143/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨578, true, (36929/250000)⟩, ⟨47, true, (3201/31250)⟩, ⟨489, true, (317143/1000000)⟩, ⟨149, true, (317143/1000000)⟩, ⟨148, true, (296523/1000000)⟩, ⟨389, true, (172367/500000)⟩, ⟨369, true, (314681/1000000)⟩, ⟨347, true, (314681/1000000)⟩, ⟨247, true, (314681/1000000)⟩, ⟨89, true, (74337/250000)⟩, ⟨49, true, (317143/1000000)⟩, ⟨48, true, (281093/1000000)⟩, ⟨34, true, (324411/1000000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨24, true, (314681/1000000)⟩, ⟨367, true, (128681/1000000)⟩, ⟨26, true, (128681/1000000)⟩, ⟨126, true, (167933/1000000)⟩, ⟨36, true, (138411/1000000)⟩, ⟨178, true, (112813/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨479, true, (131143/1000000)⟩, ⟨139, true, (62093/500000)⟩, ⟨129, true, (55607/500000)⟩, ⟨14, true, (22731/200000)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨348, false, (5983173/13805000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (21603382025309/151855000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 27, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 65, 66, 67, 68, 70, 71, 72, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 88, 89, 90, 91, 94, 95, 96, 97, 98, 103, 104, 105, 106, 107, 109, 111, 115, 116, 117, 118, 119, 121, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [46, 74, 84, 20, 85, 31, 37], ⟨369, false, (115921/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [47, 75, 85, 21, 15, 74], ⟨469, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [47, 70, 86, 24, 83, 26, 60], ⟨167, true, (49769/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [47, 64, 85, 8, 82, 10, 56], ⟨179, true, (12321/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [47, 29, 81, 9, 94, 33, 35], ⟨237, true, (96239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [47, 64, 26, 79, 45, 39], ⟨169, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [47, 31, 77, 18, 82, 73, 15], ⟨378, true, (91689/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [46, 69, 72, 75, 2, 19, 79], ⟨267, true, (129341/1000000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (129341/1000000)⟩, ⟨378, true, (91689/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨237, true, (96239/1000000)⟩, ⟨179, true, (12321/100000)⟩, ⟨167, true, (49769/500000)⟩, ⟨469, true, (34071/250000)⟩, ⟨369, false, (115921/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [45, 6, 18, 76, 98, 26, 38], ⟨26, true, (177247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [46, 7, 19, 77, 96, 37, 88], ⟨16, true, (100743/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [47, 35, 74, 21, 97, 38, 89], ⟨17, true, (11911/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,9, true⟩, [48, 36, 75, 22, 42, 84], ⟨279, true, (9347/100000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 4,5, false⟩, [11, 61, 76, 31, 82, 74, 72], ⟨457, true, (30711/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,8, false⟩, [49, 60, 77, 6, 51, 46], ⟨478, false, (143883/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,9, false⟩, [50, 61, 78, 7, 80, 20], ⟨479, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 69, 73, 2, 33, 32, 104], ⟨27, true, (6607/40000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (6607/40000)⟩, ⟨479, true, (34071/250000)⟩, ⟨478, false, (143883/250000)⟩, ⟨457, true, (30711/250000)⟩, ⟨279, true, (9347/100000)⟩, ⟨17, true, (11911/125000)⟩, ⟨16, true, (100743/1000000)⟩, ⟨26, true, (177247/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 70, 74, 3, 32, 104, 103], ⟨37, true, (183939/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [51, 13, 2, 75, 101, 7, 95], ⟨67, true, (62443/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [52, 14, 3, 76, 33, 98, 31], ⟨78, true, (166281/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [5, 69, 75, 76, 35, 2, 105], ⟨36, true, (2267/15625)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 69, 16, 17, 83, 82, 80], ⟨457, true, (6331/50000)⟩⟩, ⟨.polynomial 39, [12, 105, 95], ⟨24, true, (363247/1000000)⟩⟩, ⟨.polynomial 40, [6, 104, 94], ⟨25, true, (14047/40000)⟩⟩, ⟨.polynomial 41, [3, 107, 91], ⟨34, true, (20693/62500)⟩⟩]
def state7 : List Endpoint := [⟨34, true, (20693/62500)⟩, ⟨25, true, (14047/40000)⟩, ⟨24, true, (363247/1000000)⟩, ⟨457, true, (6331/50000)⟩, ⟨36, true, (2267/15625)⟩, ⟨78, true, (166281/1000000)⟩, ⟨67, true, (62443/500000)⟩, ⟨37, true, (183939/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨34, true, (20693/62500)⟩, ⟨25, true, (14047/40000)⟩, ⟨24, true, (363247/1000000)⟩, ⟨457, true, (6331/50000)⟩, ⟨78, true, (166281/1000000)⟩, ⟨67, true, (62443/500000)⟩, ⟨479, true, (34071/250000)⟩, ⟨279, true, (9347/100000)⟩, ⟨17, true, (11911/125000)⟩, ⟨26, true, (177247/1000000)⟩, ⟨267, true, (129341/1000000)⟩, ⟨378, true, (91689/500000)⟩, ⟨179, true, (12321/100000)⟩, ⟨167, true, (49769/500000)⟩, ⟨469, true, (34071/250000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨578, true, (36929/250000)⟩, ⟨47, true, (3201/31250)⟩, ⟨148, true, (296523/1000000)⟩, ⟨369, true, (314681/1000000)⟩, ⟨347, true, (314681/1000000)⟩, ⟨178, true, (112813/1000000)⟩, ⟨139, true, (62093/500000)⟩, ⟨129, true, (55607/500000)⟩, ⟨234, true, (21567/200000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 9, 12, 13, 15, 16, 17, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 34, 35, 47, 50, 51, 53, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 108, 111, 112, 113, 114] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [20, 67, 6], ⟨49, true, (82929/250000)⟩⟩, ⟨.polynomial 43, [71, 5, 20], ⟨58, true, (406997/1000000)⟩⟩, ⟨.polynomial 44, [7, 69, 44], ⟨69, true, (155443/500000)⟩⟩, ⟨.polynomial 45, [7, 70, 43], ⟨89, true, (352281/1000000)⟩⟩, ⟨.polynomial 46, [68, 14, 54], ⟨247, true, (315341/1000000)⟩⟩, ⟨.polynomial 47, [15, 12, 47], ⟨269, true, (315811/1000000)⟩⟩, ⟨.polynomial 48, [17, 61, 46], ⟨389, true, (184689/500000)⟩⟩, ⟨.polynomial 49, [10, 58, 54], ⟨145, true, (15631/50000)⟩⟩]
def state8 : List Endpoint := [⟨145, true, (15631/50000)⟩, ⟨389, true, (184689/500000)⟩, ⟨269, true, (315811/1000000)⟩, ⟨247, true, (315341/1000000)⟩, ⟨89, true, (352281/1000000)⟩, ⟨69, true, (155443/500000)⟩, ⟨58, true, (406997/1000000)⟩, ⟨49, true, (82929/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [59, 14, 20], ⟨149, true, (176247/500000)⟩⟩, ⟨.polynomial 51, [58, 23, 50], ⟨489, true, (80571/250000)⟩⟩, ⟨.polynomial 52, [23, 22, 52], ⟨169, true, (78937/250000)⟩⟩, ⟨.polynomial 53, [35, 23, 51], ⟨189, true, (329023/1000000)⟩⟩, ⟨.polynomial 1, [14, 38, 87, 75, 48], ⟨29, true, (119727/1000000)⟩⟩, ⟨.polynomial 54, [40, 38, 31, 70, 30], ⟨239, true, (12237/100000)⟩⟩, ⟨.polynomial 2, [80, 71, 0, 72, 46], ⟨234, true, (6877/62500)⟩⟩, ⟨.polynomial 3, [87, 78, 14, 79, 54], ⟨469, true, (17281/125000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (17281/125000)⟩, ⟨234, true, (6877/62500)⟩, ⟨239, true, (12237/100000)⟩, ⟨29, true, (119727/1000000)⟩, ⟨189, true, (329023/1000000)⟩, ⟨169, true, (78937/250000)⟩, ⟨489, true, (80571/250000)⟩, ⟨149, true, (176247/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [51, 33, 1, 7, 73], ⟨124, false, (854707/1000000)⟩⟩, ⟨.polynomial 4, [2, 7, 80, 75, 50], ⟨248, true, (59573/500000)⟩⟩, ⟨.polynomial 5, [93, 9, 86, 83, 52], ⟨14, true, (12553/100000)⟩⟩, ⟨.polynomial 6, [6, 10, 87, 82, 56], ⟨129, true, (63589/500000)⟩⟩, ⟨.polynomial 56, [6, 11, 0, 77, 55], ⟨139, true, (149911/1000000)⟩⟩, ⟨.polynomial 57, [7, 27, 84, 76, 54], ⟨279, true, (48383/500000)⟩⟩, ⟨.polynomial 8, [79, 62, 77, 12, 54], ⟨479, true, (136977/1000000)⟩⟩, ⟨.polynomial 58, [14, 99, 3, 23, 86, 96, 6], ⟨39, true, (163133/1000000)⟩⟩]
def state10 : List Endpoint := [⟨39, true, (163133/1000000)⟩, ⟨479, true, (136977/1000000)⟩, ⟨279, true, (48383/500000)⟩, ⟨139, true, (149911/1000000)⟩, ⟨129, true, (63589/500000)⟩, ⟨14, true, (12553/100000)⟩, ⟨248, true, (59573/500000)⟩, ⟨124, false, (854707/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [89, 94, 75, 25, 19, 95, 62], ⟨127, true, (73519/500000)⟩⟩, ⟨.polynomial 10, [76, 23, 73, 96, 46, 95, 63], ⟨178, true, (66213/500000)⟩⟩, ⟨.polynomial 60, [48, 28, 23, 11, 2, 90, 61], ⟨36, true, (747/4000)⟩⟩, ⟨.polynomial 13, [68, 29, 23, 91, 24, 9, 62], ⟨68, true, (5909/50000)⟩⟩, ⟨.polynomial 61, [17, 13, 50, 93, 7, 92, 63], ⟨136, true, (207919/1000000)⟩⟩, ⟨.polynomial 14, [70, 94, 17, 93, 18, 11, 64], ⟨168, true, (7679/62500)⟩⟩, ⟨.polynomial 18, [72, 95, 8, 82, 24, 81, 60], ⟨267, true, (67619/500000)⟩⟩, ⟨.polynomial 19, [73, 91, 86, 83, 53, 82, 61], ⟨367, true, (67223/500000)⟩⟩]
def state11 : List Endpoint := [⟨367, true, (67223/500000)⟩, ⟨267, true, (67619/500000)⟩, ⟨168, true, (7679/62500)⟩, ⟨136, true, (207919/1000000)⟩, ⟨68, true, (5909/50000)⟩, ⟨36, true, (747/4000)⟩, ⟨178, true, (66213/500000)⟩, ⟨127, true, (73519/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [106, 83, 103, 55, 105, 35, 48], ⟨47, true, (55833/500000)⟩⟩, ⟨.polynomial 63, [18, 77, 90, 95, 19, 36, 68], ⟨357, true, (102989/1000000)⟩⟩, ⟨.polynomial 64, [108, 46, 105, 89, 107, 78, 50], ⟨79, true, (96519/1000000)⟩⟩, ⟨.polynomial 23, [8, 107, 94], ⟨34, true, (1491/4000)⟩⟩, ⟨.polynomial 24, [108, 8, 85], ⟨48, true, (15209/50000)⟩⟩, ⟨.polynomial 65, [42, 2, 79], ⟨69, true, (62881/200000)⟩⟩, ⟨.polynomial 26, [42, 3, 78], ⟨89, true, (1779/5000)⟩⟩, ⟨.polynomial 27, [103, 8, 89], ⟨247, true, (160619/500000)⟩⟩]
def state12 : List Endpoint := [⟨247, true, (160619/500000)⟩, ⟨89, true, (1779/5000)⟩, ⟨69, true, (62881/200000)⟩, ⟨48, true, (15209/50000)⟩, ⟨34, true, (1491/4000)⟩, ⟨79, true, (96519/1000000)⟩, ⟨357, true, (102989/1000000)⟩, ⟨47, true, (55833/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨247, true, (160619/500000)⟩, ⟨89, true, (1779/5000)⟩, ⟨69, true, (62881/200000)⟩, ⟨48, true, (15209/50000)⟩, ⟨34, true, (1491/4000)⟩, ⟨79, true, (96519/1000000)⟩, ⟨357, true, (102989/1000000)⟩, ⟨47, true, (55833/500000)⟩, ⟨367, true, (67223/500000)⟩, ⟨267, true, (67619/500000)⟩, ⟨168, true, (7679/62500)⟩, ⟨136, true, (207919/1000000)⟩, ⟨178, true, (66213/500000)⟩, ⟨127, true, (73519/500000)⟩, ⟨479, true, (136977/1000000)⟩, ⟨279, true, (48383/500000)⟩, ⟨139, true, (149911/1000000)⟩, ⟨129, true, (63589/500000)⟩, ⟨14, true, (12553/100000)⟩, ⟨124, false, (854707/1000000)⟩, ⟨469, true, (17281/125000)⟩, ⟨234, true, (6877/62500)⟩, ⟨239, true, (12237/100000)⟩, ⟨29, true, (119727/1000000)⟩, ⟨145, true, (15631/50000)⟩, ⟨389, true, (184689/500000)⟩, ⟨25, true, (14047/40000)⟩, ⟨24, true, (363247/1000000)⟩, ⟨457, true, (6331/50000)⟩, ⟨17, true, (11911/125000)⟩, ⟨26, true, (177247/1000000)⟩, ⟨179, true, (12321/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨578, true, (36929/250000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 32, 33, 41, 42, 43, 48, 49, 52, 55, 56, 57, 59, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [34, 64, 38], ⟨139, false, (301291/500000)⟩⟩, ⟨.polynomial 28, [67, 9, 58], ⟨347, true, (160223/500000)⟩⟩, ⟨.polynomial 67, [8, 64, 53], ⟨359, true, (288989/1000000)⟩⟩, ⟨.polynomial 29, [11, 65, 52], ⟨369, true, (160223/500000)⟩⟩, ⟨.polynomial 31, [63, 60, 14], ⟨148, true, (4826/15625)⟩⟩, ⟨.polynomial 32, [63, 19, 36], ⟨149, true, (353187/1000000)⟩⟩, ⟨.polynomial 33, [62, 26, 54], ⟨489, true, (40531/125000)⟩⟩, ⟨.polynomial 36, [28], ⟨123, true, (6877/62500)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (6877/62500)⟩, ⟨489, true, (40531/125000)⟩, ⟨149, true, (353187/1000000)⟩, ⟨148, true, (4826/15625)⟩, ⟨369, true, (160223/500000)⟩, ⟨359, true, (288989/1000000)⟩, ⟨347, true, (160223/500000)⟩, ⟨139, false, (301291/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [32], ⟨134, false, (34369/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [55, 80, 87, 39, 38, 22, 67], ⟨167, true, (100591/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [55, 38, 86, 17, 84, 4, 63], ⟨179, true, (32017/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 25, 26, 11, 84, 76, 36], ⟨378, true, (194293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [3, 71, 23, 78, 76, 6], ⟨469, true, (1771/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [4, 72, 24, 79, 12, 51], ⟨169, false, (64111/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [55, 1, 10, 80, 96, 41, 37], ⟨26, true, (99569/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [56, 2, 11, 81, 94, 33, 89], ⟨16, true, (105419/1000000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (105419/1000000)⟩, ⟨26, true, (99569/500000)⟩, ⟨169, false, (64111/125000)⟩, ⟨469, true, (1771/12500)⟩, ⟨378, true, (194293/1000000)⟩, ⟨179, true, (32017/250000)⟩, ⟨167, true, (100591/1000000)⟩, ⟨134, false, (34369/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 30, 78, 14, 95, 34, 90], ⟨17, true, (24151/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,9, true⟩, [58, 31, 79, 15, 39, 87], ⟨279, true, (96867/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,9, false⟩, [58, 65, 80, 6, 82, 11], ⟨479, true, (68621/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 73, 77, 47, 46, 45, 100], ⟨27, true, (8919/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [58, 9, 1, 78, 98, 4, 22], ⟨67, true, (65867/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [59, 10, 2, 79, 24, 96, 22], ⟨78, true, (3649/20000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 71, 11, 12, 46, 83, 82], ⟨457, true, (66411/500000)⟩⟩, ⟨.polynomial 39, [8, 101, 94], ⟨24, true, (192569/500000)⟩⟩]
def state15 : List Endpoint := [⟨24, true, (192569/500000)⟩, ⟨457, true, (66411/500000)⟩, ⟨78, true, (3649/20000)⟩, ⟨67, true, (65867/500000)⟩, ⟨27, true, (8919/50000)⟩, ⟨479, true, (68621/500000)⟩, ⟨279, true, (96867/1000000)⟩, ⟨17, true, (24151/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [4, 100, 93], ⟨25, true, (18219/50000)⟩⟩, ⟨.polynomial 43, [101, 3, 60], ⟨58, true, (211583/500000)⟩⟩, ⟨.polynomial 44, [5, 31, 75], ⟨69, true, (321253/1000000)⟩⟩, ⟨.polynomial 45, [5, 32, 74], ⟨89, true, (371969/1000000)⟩⟩, ⟨.polynomial 47, [37, 10, 77], ⟨269, true, (65021/200000)⟩⟩, ⟨.polynomial 48, [17, 91, 76], ⟨389, true, (380293/1000000)⟩⟩, ⟨.polynomial 49, [7, 88, 84], ⟨145, true, (159411/500000)⟩⟩, ⟨.polynomial 50, [89, 12, 20], ⟨149, true, (35831/100000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (35831/100000)⟩, ⟨145, true, (159411/500000)⟩, ⟨389, true, (380293/1000000)⟩, ⟨269, true, (65021/200000)⟩, ⟨89, true, (371969/1000000)⟩, ⟨69, true, (321253/1000000)⟩, ⟨58, true, (211583/500000)⟩, ⟨25, true, (18219/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨149, true, (35831/100000)⟩, ⟨145, true, (159411/500000)⟩, ⟨389, true, (380293/1000000)⟩, ⟨269, true, (65021/200000)⟩, ⟨89, true, (371969/1000000)⟩, ⟨69, true, (321253/1000000)⟩, ⟨58, true, (211583/500000)⟩, ⟨25, true, (18219/50000)⟩, ⟨24, true, (192569/500000)⟩, ⟨457, true, (66411/500000)⟩, ⟨78, true, (3649/20000)⟩, ⟨67, true, (65867/500000)⟩, ⟨479, true, (68621/500000)⟩, ⟨17, true, (24151/250000)⟩, ⟨26, true, (99569/500000)⟩, ⟨469, true, (1771/12500)⟩, ⟨378, true, (194293/1000000)⟩, ⟨179, true, (32017/250000)⟩, ⟨167, true, (100591/1000000)⟩, ⟨134, false, (34369/50000)⟩, ⟨123, true, (6877/62500)⟩, ⟨148, true, (4826/15625)⟩, ⟨369, true, (160223/500000)⟩, ⟨359, true, (288989/1000000)⟩, ⟨347, true, (160223/500000)⟩, ⟨34, true, (1491/4000)⟩, ⟨178, true, (66213/500000)⟩, ⟨139, true, (149911/1000000)⟩, ⟨129, true, (63589/500000)⟩, ⟨124, false, (854707/1000000)⟩, ⟨234, true, (6877/62500)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 36, 44, 48, 49, 51, 53, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [53, 15, 45], ⟨489, true, (1024/3125)⟩⟩, ⟨.polynomial 52, [19, 18, 47], ⟨169, true, (321659/1000000)⟩⟩, ⟨.polynomial 53, [28, 19, 46], ⟨189, true, (176747/500000)⟩⟩, ⟨.polynomial 1, [11, 31, 81, 70, 32], ⟨29, true, (132821/1000000)⟩⟩, ⟨.polynomial 54, [34, 31, 24, 65, 23], ⟨239, true, (8443/62500)⟩⟩, ⟨.polynomial 2, [75, 66, 0, 67, 42], ⟨234, true, (55873/500000)⟩⟩, ⟨.polynomial 55, [46, 25, 0, 6, 67], ⟨124, false, (20261/25000)⟩⟩, ⟨.polynomial 4, [1, 6, 74, 69, 45], ⟨248, true, (120523/1000000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (120523/1000000)⟩, ⟨124, false, (20261/25000)⟩, ⟨234, true, (55873/500000)⟩, ⟨239, true, (8443/62500)⟩, ⟨29, true, (132821/1000000)⟩, ⟨189, true, (176747/500000)⟩, ⟨169, true, (321659/1000000)⟩, ⟨489, true, (1024/3125)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 68, [71, 8, 69, 64, 27], ⟨469, true, (142373/1000000)⟩⟩, ⟨.polynomial 5, [87, 9, 80, 78, 48], ⟨14, true, (126469/1000000)⟩⟩, ⟨.polynomial 6, [6, 10, 81, 77, 51], ⟨129, true, (66799/500000)⟩⟩, ⟨.polynomial 56, [6, 11, 0, 72, 51], ⟨139, true, (32201/200000)⟩⟩, ⟨.polynomial 57, [7, 24, 79, 71, 50], ⟨279, true, (19797/200000)⟩⟩, ⟨.polynomial 8, [74, 57, 72, 12, 50], ⟨479, true, (17213/125000)⟩⟩, ⟨.polynomial 58, [14, 93, 3, 39, 81, 90, 7], ⟨39, true, (182201/1000000)⟩⟩, ⟨.polynomial 10, [70, 21, 67, 89, 36, 88, 57], ⟨178, true, (136269/1000000)⟩⟩]
def state18 : List Endpoint := [⟨178, true, (136269/1000000)⟩, ⟨39, true, (182201/1000000)⟩, ⟨479, true, (17213/125000)⟩, ⟨279, true, (19797/200000)⟩, ⟨139, true, (32201/200000)⟩, ⟨129, true, (66799/500000)⟩, ⟨14, true, (126469/1000000)⟩, ⟨469, true, (142373/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 60, [38, 24, 21, 10, 1, 84, 56], ⟨36, true, (40219/200000)⟩⟩, ⟨.polynomial 13, [62, 25, 21, 85, 22, 9, 57], ⟨68, true, (62253/500000)⟩⟩, ⟨.polynomial 61, [16, 12, 40, 87, 6, 86, 58], ⟨136, true, (213259/1000000)⟩⟩, ⟨.polynomial 14, [64, 88, 16, 87, 17, 11, 59], ⟨168, true, (126769/1000000)⟩⟩, ⟨.polynomial 18, [66, 89, 7, 76, 23, 75, 55], ⟨267, true, (68549/500000)⟩⟩, ⟨.polynomial 19, [67, 85, 80, 77, 43, 76, 56], ⟨367, true, (67689/500000)⟩⟩, ⟨.polynomial 62, [99, 77, 96, 46, 98, 31, 54], ⟨47, true, (11321/100000)⟩⟩, ⟨.polynomial 63, [17, 71, 84, 89, 18, 32, 63], ⟨357, true, (26491/250000)⟩⟩]
def state19 : List Endpoint := [⟨357, true, (26491/250000)⟩, ⟨47, true, (11321/100000)⟩, ⟨367, true, (67689/500000)⟩, ⟨267, true, (68549/500000)⟩, ⟨168, true, (126769/1000000)⟩, ⟨136, true, (213259/1000000)⟩, ⟨68, true, (62253/500000)⟩, ⟨36, true, (40219/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 69, [32, 41, 91, 37, 20, 79, 65], ⟨127, true, (153359/1000000)⟩⟩, ⟨.polynomial 70, [90, 69, 82, 41, 48, 77, 63], ⟨578, true, (18563/125000)⟩⟩, ⟨.polynomial 71, [51, 43, 16, 85, 102, 12, 45], ⟨79, true, (105189/1000000)⟩⟩, ⟨.polynomial 72, [21, 44, 96, 86, 47, 13, 46], ⟨279, true, (25071/250000)⟩⟩, ⟨.polynomial 23, [11, 103, 91], ⟨34, true, (77419/200000)⟩⟩, ⟨.polynomial 24, [104, 11, 82], ⟨48, true, (155253/500000)⟩⟩, ⟨.polynomial 65, [41, 3, 76], ⟨69, true, (329923/1000000)⟩⟩, ⟨.polynomial 26, [41, 4, 75], ⟨89, true, (380639/1000000)⟩⟩]
def state20 : List Endpoint := [⟨89, true, (380639/1000000)⟩, ⟨69, true, (329923/1000000)⟩, ⟨48, true, (155253/500000)⟩, ⟨34, true, (77419/200000)⟩, ⟨279, true, (25071/250000)⟩, ⟨79, true, (105189/1000000)⟩, ⟨578, true, (18563/125000)⟩, ⟨127, true, (153359/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨89, true, (380639/1000000)⟩, ⟨69, true, (329923/1000000)⟩, ⟨48, true, (155253/500000)⟩, ⟨34, true, (77419/200000)⟩, ⟨279, true, (25071/250000)⟩, ⟨79, true, (105189/1000000)⟩, ⟨578, true, (18563/125000)⟩, ⟨127, true, (153359/1000000)⟩, ⟨357, true, (26491/250000)⟩, ⟨47, true, (11321/100000)⟩, ⟨367, true, (67689/500000)⟩, ⟨267, true, (68549/500000)⟩, ⟨168, true, (126769/1000000)⟩, ⟨136, true, (213259/1000000)⟩, ⟨178, true, (136269/1000000)⟩, ⟨479, true, (17213/125000)⟩, ⟨139, true, (32201/200000)⟩, ⟨129, true, (66799/500000)⟩, ⟨14, true, (126469/1000000)⟩, ⟨469, true, (142373/1000000)⟩, ⟨124, false, (20261/25000)⟩, ⟨234, true, (55873/500000)⟩, ⟨29, true, (132821/1000000)⟩, ⟨145, true, (159411/500000)⟩, ⟨389, true, (380293/1000000)⟩, ⟨25, true, (18219/50000)⟩, ⟨24, true, (192569/500000)⟩, ⟨457, true, (66411/500000)⟩, ⟨17, true, (24151/250000)⟩, ⟨26, true, (99569/500000)⟩, ⟨179, true, (32017/250000)⟩, ⟨134, false, (34369/50000)⟩, ⟨56, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 20, 21, 22, 23, 25, 26, 28, 33, 34, 39, 40, 41, 45, 46, 49, 51, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 27, [67, 11, 53], ⟨247, true, (161549/500000)⟩⟩, ⟨.polynomial 73, [12, 5, 46], ⟨269, true, (165191/500000)⟩⟩, ⟨.polynomial 66, [33, 62, 37], ⟨139, false, (284481/500000)⟩⟩, ⟨.polynomial 67, [11, 61, 50], ⟨359, true, (72991/250000)⟩⟩, ⟨.polynomial 29, [14, 62, 49], ⟨369, true, (160689/500000)⟩⟩, ⟨.polynomial 31, [60, 57, 17], ⟨148, true, (312769/1000000)⟩⟩, ⟨.polynomial 32, [60, 21, 36], ⟨149, true, (89693/250000)⟩⟩, ⟨.polynomial 33, [59, 26, 51], ⟨489, true, (328373/1000000)⟩⟩]
def state21 : List Endpoint := [⟨489, true, (328373/1000000)⟩, ⟨149, true, (89693/250000)⟩, ⟨148, true, (312769/1000000)⟩, ⟨369, true, (160689/500000)⟩, ⟨359, true, (72991/250000)⟩, ⟨139, false, (284481/500000)⟩, ⟨269, true, (165191/500000)⟩, ⟨247, true, (161549/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 36, [29], ⟨123, true, (55873/500000)⟩⟩, ⟨.polynomial 37, [32], ⟨134, false, (340589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [52, 77, 84, 39, 38, 17, 64], ⟨167, true, (101621/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [52, 38, 83, 20, 81, 4, 60], ⟨179, true, (128821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [51, 27, 16, 11, 88, 30, 82], ⟨17, true, (96829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [52, 28, 17, 12, 82, 74, 37], ⟨378, true, (198903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [4, 69, 27, 76, 74, 7], ⟨469, true, (143733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 70, 28, 77, 12, 50], ⟨169, false, (99219/200000)⟩⟩]
def state22 : List Endpoint := [⟨169, false, (99219/200000)⟩, ⟨469, true, (143733/1000000)⟩, ⟨378, true, (198903/1000000)⟩, ⟨17, true, (96829/1000000)⟩, ⟨179, true, (128821/1000000)⟩, ⟨167, true, (101621/1000000)⟩, ⟨134, false, (340589/500000)⟩, ⟨123, true, (55873/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [54, 1, 11, 78, 93, 42, 38], ⟨26, true, (209271/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [55, 2, 12, 79, 92, 35, 87], ⟨16, true, (21163/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,9, false⟩, [55, 61, 76, 4, 78, 10], ⟨479, true, (68899/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [55, 69, 73, 46, 45, 44, 95], ⟨27, true, (3681/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [55, 8, 1, 74, 94, 2, 21], ⟨67, true, (33587/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [56, 9, 2, 75, 23, 92, 21], ⟨78, true, (37631/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 67, 10, 11, 45, 79, 78], ⟨457, true, (135333/1000000)⟩⟩, ⟨.polynomial 39, [6, 97, 90], ⟨24, true, (395271/1000000)⟩⟩]
def state23 : List Endpoint := [⟨24, true, (395271/1000000)⟩, ⟨457, true, (135333/1000000)⟩, ⟨78, true, (37631/200000)⟩, ⟨67, true, (33587/250000)⟩, ⟨27, true, (3681/20000)⟩, ⟨479, true, (68899/500000)⟩, ⟨16, true, (21163/200000)⟩, ⟨26, true, (209271/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [4, 96, 89], ⟨25, true, (7401/20000)⟩⟩, ⟨.polynomial 42, [34, 30, 6], ⟨49, true, (356197/1000000)⟩⟩, ⟨.polynomial 43, [98, 4, 32], ⟨58, true, (429659/1000000)⟩⟩, ⟨.polynomial 44, [6, 32, 72], ⟨69, true, (332537/1000000)⟩⟩, ⟨.polynomial 45, [6, 33, 71], ⟨89, true, (48293/125000)⟩⟩, ⟨.polynomial 48, [15, 87, 72], ⟨389, true, (384903/1000000)⟩⟩, ⟨.polynomial 49, [7, 84, 80], ⟨145, true, (321333/1000000)⟩⟩, ⟨.polynomial 50, [85, 12, 19], ⟨149, true, (359619/1000000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (359619/1000000)⟩, ⟨145, true, (321333/1000000)⟩, ⟨389, true, (384903/1000000)⟩, ⟨89, true, (48293/125000)⟩, ⟨69, true, (332537/1000000)⟩, ⟨58, true, (429659/1000000)⟩, ⟨49, true, (356197/1000000)⟩, ⟨25, true, (7401/20000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨149, true, (359619/1000000)⟩, ⟨145, true, (321333/1000000)⟩, ⟨389, true, (384903/1000000)⟩, ⟨89, true, (48293/125000)⟩, ⟨69, true, (332537/1000000)⟩, ⟨58, true, (429659/1000000)⟩, ⟨49, true, (356197/1000000)⟩, ⟨25, true, (7401/20000)⟩, ⟨24, true, (395271/1000000)⟩, ⟨457, true, (135333/1000000)⟩, ⟨78, true, (37631/200000)⟩, ⟨67, true, (33587/250000)⟩, ⟨26, true, (209271/1000000)⟩, ⟨469, true, (143733/1000000)⟩, ⟨378, true, (198903/1000000)⟩, ⟨17, true, (96829/1000000)⟩, ⟨179, true, (128821/1000000)⟩, ⟨167, true, (101621/1000000)⟩, ⟨134, false, (340589/500000)⟩, ⟨123, true, (55873/500000)⟩, ⟨148, true, (312769/1000000)⟩, ⟨369, true, (160689/500000)⟩, ⟨359, true, (72991/250000)⟩, ⟨139, false, (284481/500000)⟩, ⟨269, true, (165191/500000)⟩, ⟨34, true, (77419/200000)⟩, ⟨279, true, (25071/250000)⟩, ⟨178, true, (136269/1000000)⟩, ⟨139, true, (32201/200000)⟩, ⟨129, true, (66799/500000)⟩, ⟨124, false, (20261/25000)⟩, ⟨234, true, (55873/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 35, 36, 46, 48, 49, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 51, [52, 13, 44], ⟨489, true, (329733/1000000)⟩⟩, ⟨.polynomial 52, [18, 17, 46], ⟨169, true, (161721/500000)⟩⟩, ⟨.polynomial 53, [29, 18, 45], ⟨189, true, (35809/100000)⟩⟩, ⟨.polynomial 1, [11, 32, 79, 69, 33], ⟨29, true, (144797/1000000)⟩⟩, ⟨.polynomial 54, [35, 32, 23, 64, 22], ⟨239, true, (70131/500000)⟩⟩, ⟨.polynomial 2, [74, 65, 0, 66, 42], ⟨234, true, (28111/250000)⟩⟩, ⟨.polynomial 55, [45, 24, 0, 6, 66], ⟨124, false, (401017/500000)⟩⟩, ⟨.polynomial 4, [1, 6, 73, 68, 45], ⟨248, true, (121071/1000000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (121071/1000000)⟩, ⟨124, false, (401017/500000)⟩, ⟨234, true, (28111/250000)⟩, ⟨239, true, (70131/500000)⟩, ⟨29, true, (144797/1000000)⟩, ⟨189, true, (35809/100000)⟩, ⟨169, true, (161721/500000)⟩, ⟨489, true, (329733/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 68, [70, 8, 68, 63, 26], ⟨469, true, (17981/125000)⟩⟩, ⟨.polynomial 74, [84, 9, 79, 72, 32], ⟨14, true, (25631/200000)⟩⟩, ⟨.polynomial 6, [6, 10, 80, 76, 50], ⟨129, true, (17367/125000)⟩⟩, ⟨.polynomial 56, [6, 11, 0, 71, 50], ⟨139, true, (41889/250000)⟩⟩, ⟨.polynomial 8, [72, 55, 70, 11, 49], ⟨479, true, (137981/1000000)⟩⟩, ⟨.polynomial 58, [13, 90, 2, 38, 79, 88, 6], ⟨39, true, (47307/250000)⟩⟩, ⟨.polynomial 10, [68, 19, 65, 87, 34, 86, 55], ⟨178, true, (13767/100000)⟩⟩, ⟨.polynomial 60, [36, 23, 19, 9, 1, 82, 54], ⟨36, true, (207669/1000000)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (207669/1000000)⟩, ⟨178, true, (13767/100000)⟩, ⟨39, true, (47307/250000)⟩, ⟨479, true, (137981/1000000)⟩, ⟨139, true, (41889/250000)⟩, ⟨129, true, (17367/125000)⟩, ⟨14, true, (25631/200000)⟩, ⟨469, true, (17981/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 13, [60, 24, 19, 83, 20, 8, 55], ⟨68, true, (64433/500000)⟩⟩, ⟨.polynomial 61, [15, 11, 38, 85, 5, 84, 56], ⟨136, true, (21489/100000)⟩⟩, ⟨.polynomial 14, [62, 86, 15, 85, 16, 10, 57], ⟨168, true, (25541/200000)⟩⟩, ⟨.polynomial 75, [44, 8, 79, 95, 25, 38, 12], ⟨39, true, (197157/1000000)⟩⟩, ⟨.polynomial 18, [65, 88, 46, 75, 44, 74, 55], ⟨267, true, (1727/12500)⟩⟩, ⟨.polynomial 19, [66, 84, 79, 76, 42, 75, 56], ⟨367, true, (135529/1000000)⟩⟩, ⟨.polynomial 63, [16, 69, 82, 87, 17, 31, 61], ⟨357, true, (13403/125000)⟩⟩, ⟨.polynomial 69, [31, 39, 89, 38, 19, 77, 63], ⟨127, true, (156773/1000000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (156773/1000000)⟩, ⟨357, true, (13403/125000)⟩, ⟨367, true, (135529/1000000)⟩, ⟨267, true, (1727/12500)⟩, ⟨39, true, (197157/1000000)⟩, ⟨168, true, (25541/200000)⟩, ⟨136, true, (21489/100000)⟩, ⟨68, true, (64433/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 70, [88, 67, 80, 38, 46, 75, 62], ⟨578, true, (37501/250000)⟩⟩, ⟨.polynomial 71, [50, 41, 15, 83, 100, 12, 43], ⟨79, true, (5477/50000)⟩⟩, ⟨.polynomial 72, [20, 42, 94, 84, 45, 13, 44], ⟨279, true, (20369/200000)⟩⟩, ⟨.polynomial 76, [17, 70, 81, 30, 42, 26, 60], ⟨47, true, (115617/1000000)⟩⟩, ⟨.polynomial 23, [12, 102, 90], ⟨34, true, (393669/1000000)⟩⟩, ⟨.polynomial 24, [103, 12, 81], ⟨48, true, (157433/500000)⟩⟩, ⟨.polynomial 65, [41, 4, 75], ⟨69, true, (42111/125000)⟩⟩, ⟨.polynomial 26, [41, 5, 74], ⟨89, true, (78139/200000)⟩⟩]
def state28 : List Endpoint := [⟨89, true, (78139/200000)⟩, ⟨69, true, (42111/125000)⟩, ⟨48, true, (157433/500000)⟩, ⟨34, true, (393669/1000000)⟩, ⟨47, true, (115617/1000000)⟩, ⟨279, true, (20369/200000)⟩, ⟨79, true, (5477/50000)⟩, ⟨578, true, (37501/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 27, [99, 11, 85], ⟨247, true, (1013/3125)⟩⟩, ⟨.polynomial 73, [12, 6, 78], ⟨269, true, (66601/200000)⟩⟩, ⟨.polynomial 66, [52, 94, 69], ⟨139, false, (14069/25000)⟩⟩, ⟨.polynomial 67, [12, 93, 82], ⟨359, true, (36653/125000)⟩⟩, ⟨.polynomial 29, [14, 94, 81], ⟨369, true, (321529/1000000)⟩⟩, ⟨.polynomial 31, [92, 89, 18], ⟨148, true, (62741/200000)⟩⟩, ⟨.polynomial 32, [92, 25, 54], ⟨149, true, (179901/500000)⟩⟩, ⟨.polynomial 33, [91, 30, 83], ⟨489, true, (41231/125000)⟩⟩]
def state29 : List Endpoint := [⟨489, true, (41231/125000)⟩, ⟨149, true, (179901/500000)⟩, ⟨148, true, (62741/200000)⟩, ⟨369, true, (321529/1000000)⟩, ⟨359, true, (36653/125000)⟩, ⟨139, false, (14069/25000)⟩, ⟨269, true, (66601/200000)⟩, ⟨247, true, (1013/3125)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨489, true, (41231/125000)⟩, ⟨149, true, (179901/500000)⟩, ⟨148, true, (62741/200000)⟩, ⟨369, true, (321529/1000000)⟩, ⟨359, true, (36653/125000)⟩, ⟨139, false, (14069/25000)⟩, ⟨269, true, (66601/200000)⟩, ⟨247, true, (1013/3125)⟩, ⟨89, true, (78139/200000)⟩, ⟨69, true, (42111/125000)⟩, ⟨48, true, (157433/500000)⟩, ⟨34, true, (393669/1000000)⟩, ⟨47, true, (115617/1000000)⟩, ⟨279, true, (20369/200000)⟩, ⟨79, true, (5477/50000)⟩, ⟨578, true, (37501/250000)⟩, ⟨127, true, (156773/1000000)⟩, ⟨39, true, (197157/1000000)⟩, ⟨136, true, (21489/100000)⟩, ⟨178, true, (13767/100000)⟩, ⟨479, true, (137981/1000000)⟩, ⟨139, true, (41889/250000)⟩, ⟨129, true, (17367/125000)⟩, ⟨14, true, (25631/200000)⟩, ⟨124, false, (401017/500000)⟩, ⟨234, true, (28111/250000)⟩, ⟨29, true, (144797/1000000)⟩, ⟨145, true, (321333/1000000)⟩, ⟨389, true, (384903/1000000)⟩, ⟨25, true, (7401/20000)⟩, ⟨24, true, (395271/1000000)⟩, ⟨457, true, (135333/1000000)⟩, ⟨26, true, (209271/1000000)⟩, ⟨17, true, (96829/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 25, 27, 28, 29, 30, 33, 34, 36, 41, 42, 47, 48, 49, 52, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 36, [25], ⟨123, true, (28111/250000)⟩⟩, ⟨.polynomial 37, [28], ⟨134, false, (678667/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [46, 71, 78, 34, 35, 18, 58], ⟨167, true, (102111/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [46, 34, 77, 15, 75, 4, 54], ⟨179, true, (403/3125)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [45, 24, 17, 11, 82, 27, 76], ⟨17, true, (24271/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [46, 25, 18, 12, 76, 68, 33], ⟨378, true, (50239/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [4, 63, 24, 70, 68, 7], ⟨469, true, (28881/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 64, 25, 71, 12, 44], ⟨169, false, (494951/1000000)⟩⟩]
def state30 : List Endpoint := [⟨169, false, (494951/1000000)⟩, ⟨469, true, (28881/200000)⟩, ⟨378, true, (50239/250000)⟩, ⟨17, true, (24271/250000)⟩, ⟨179, true, (403/3125)⟩, ⟨167, true, (102111/1000000)⟩, ⟨134, false, (678667/1000000)⟩, ⟨123, true, (28111/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [48, 1, 11, 72, 87, 38, 34], ⟨26, true, (53633/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [49, 2, 12, 73, 86, 32, 81], ⟨16, true, (106467/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,9, false⟩, [49, 55, 70, 4, 72, 10], ⟨479, true, (34499/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [49, 63, 67, 42, 41, 40, 89], ⟨27, true, (46651/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [49, 8, 1, 68, 88, 2, 21], ⟨67, true, (27127/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [50, 9, 2, 69, 23, 86, 21], ⟨78, true, (190809/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 61, 10, 11, 41, 73, 72], ⟨457, true, (135903/1000000)⟩⟩, ⟨.polynomial 39, [6, 91, 84], ⟨24, true, (100133/250000)⟩⟩]
def state31 : List Endpoint := [⟨24, true, (100133/250000)⟩, ⟨457, true, (135903/1000000)⟩, ⟨78, true, (190809/1000000)⟩, ⟨67, true, (27127/200000)⟩, ⟨27, true, (46651/250000)⟩, ⟨479, true, (34499/250000)⟩, ⟨16, true, (106467/1000000)⟩, ⟨26, true, (53633/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 40, [4, 90, 83], ⟨25, true, (93151/250000)⟩⟩, ⟨.polynomial 42, [29, 31, 6], ⟨49, true, (363153/1000000)⟩⟩, ⟨.polynomial 43, [92, 4, 33], ⟨58, true, (433813/1000000)⟩⟩, ⟨.polynomial 44, [6, 33, 66], ⟨69, true, (13527/40000)⟩⟩, ⟨.polynomial 45, [6, 34, 65], ⟨89, true, (393349/1000000)⟩⟩, ⟨.polynomial 48, [15, 81, 66], ⟨389, true, (96739/250000)⟩⟩, ⟨.polynomial 49, [7, 78, 74], ⟨145, true, (321903/1000000)⟩⟩, ⟨.polynomial 50, [79, 12, 19], ⟨149, true, (89989/250000)⟩⟩]
def state32 : List Endpoint := [⟨149, true, (89989/250000)⟩, ⟨145, true, (321903/1000000)⟩, ⟨389, true, (96739/250000)⟩, ⟨89, true, (393349/1000000)⟩, ⟨69, true, (13527/40000)⟩, ⟨58, true, (433813/1000000)⟩, ⟨49, true, (363153/1000000)⟩, ⟨25, true, (93151/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 51, [78, 17, 70], ⟨489, true, (66081/200000)⟩⟩, ⟨.polynomial 52, [22, 21, 72], ⟨169, true, (324071/1000000)⟩⟩, ⟨.polynomial 53, [45, 22, 71], ⟨189, true, (35963/100000)⟩⟩, ⟨.polynomial 1, [11, 49, 105, 95, 51], ⟨29, true, (4683/31250)⟩⟩, ⟨.polynomial 54, [53, 49, 27, 90, 26], ⟨239, true, (28549/200000)⟩⟩, ⟨.polynomial 2, [100, 91, 0, 92, 68], ⟨234, true, (56389/500000)⟩⟩, ⟨.polynomial 55, [71, 28, 0, 6, 92], ⟨124, false, (159727/200000)⟩⟩, ⟨.polynomial 4, [1, 6, 99, 94, 71], ⟨248, true, (30323/250000)⟩⟩]
def state33 : List Endpoint := [⟨248, true, (30323/250000)⟩, ⟨124, false, (159727/200000)⟩, ⟨234, true, (56389/500000)⟩, ⟨239, true, (28549/200000)⟩, ⟨29, true, (4683/31250)⟩, ⟨189, true, (35963/100000)⟩, ⟨169, true, (324071/1000000)⟩, ⟨489, true, (66081/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨248, true, (30323/250000)⟩, ⟨124, false, (159727/200000)⟩, ⟨234, true, (56389/500000)⟩, ⟨239, true, (28549/200000)⟩, ⟨29, true, (4683/31250)⟩, ⟨189, true, (35963/100000)⟩, ⟨169, true, (324071/1000000)⟩, ⟨489, true, (66081/200000)⟩, ⟨149, true, (89989/250000)⟩, ⟨145, true, (321903/1000000)⟩, ⟨389, true, (96739/250000)⟩, ⟨89, true, (393349/1000000)⟩, ⟨69, true, (13527/40000)⟩, ⟨58, true, (433813/1000000)⟩, ⟨49, true, (363153/1000000)⟩, ⟨25, true, (93151/250000)⟩, ⟨24, true, (100133/250000)⟩, ⟨457, true, (135903/1000000)⟩, ⟨78, true, (190809/1000000)⟩, ⟨67, true, (27127/200000)⟩, ⟨26, true, (53633/250000)⟩, ⟨378, true, (50239/250000)⟩, ⟨17, true, (24271/250000)⟩, ⟨179, true, (403/3125)⟩, ⟨134, false, (678667/1000000)⟩, ⟨123, true, (28111/250000)⟩, ⟨148, true, (62741/200000)⟩, ⟨369, true, (321529/1000000)⟩, ⟨359, true, (36653/125000)⟩, ⟨139, false, (14069/25000)⟩, ⟨269, true, (66601/200000)⟩, ⟨34, true, (393669/1000000)⟩, ⟨279, true, (20369/200000)⟩, ⟨39, true, (197157/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 26, 27, 28, 30, 31, 34, 35, 36, 37, 38, 43, 45, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 68, [64, 8, 62, 57, 24], ⟨469, true, (144427/1000000)⟩⟩, ⟨.polynomial 74, [78, 9, 73, 66, 30], ⟨14, true, (129623/1000000)⟩⟩, ⟨.polynomial 6, [6, 10, 74, 70, 44], ⟨129, true, (35291/250000)⟩⟩, ⟨.polynomial 56, [6, 11, 0, 65, 44], ⟨139, true, (85197/500000)⟩⟩, ⟨.polynomial 8, [66, 49, 64, 11, 43], ⟨479, true, (138071/1000000)⟩⟩, ⟨.polynomial 10, [61, 18, 58, 80, 31, 79, 48], ⟨178, true, (34589/250000)⟩⟩, ⟨.polynomial 60, [33, 22, 18, 8, 39, 75, 47], ⟨36, true, (211361/1000000)⟩⟩, ⟨.polynomial 13, [53, 23, 18, 76, 19, 7, 48], ⟨68, true, (16379/125000)⟩⟩]
def state34 : List Endpoint := [⟨68, true, (16379/125000)⟩, ⟨36, true, (211361/1000000)⟩, ⟨178, true, (34589/250000)⟩, ⟨479, true, (138071/1000000)⟩, ⟨139, true, (85197/500000)⟩, ⟨129, true, (35291/250000)⟩, ⟨14, true, (129623/1000000)⟩, ⟨469, true, (144427/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 61, [14, 10, 35, 78, 4, 77, 49], ⟨136, true, (215469/1000000)⟩⟩, ⟨.polynomial 14, [55, 79, 14, 78, 15, 9, 50], ⟨168, true, (128037/1000000)⟩⟩, ⟨.polynomial 75, [41, 7, 72, 88, 24, 35, 11], ⟨39, true, (201529/1000000)⟩⟩, ⟨.polynomial 18, [58, 81, 43, 68, 41, 67, 48], ⟨267, true, (34709/250000)⟩⟩, ⟨.polynomial 19, [59, 77, 72, 69, 39, 68, 49], ⟨367, true, (135553/1000000)⟩⟩, ⟨.polynomial 63, [15, 62, 75, 80, 16, 30, 54], ⟨357, true, (21547/200000)⟩⟩, ⟨.polynomial 69, [30, 37, 82, 36, 18, 70, 56], ⟨127, true, (79209/500000)⟩⟩, ⟨.polynomial 70, [81, 60, 73, 36, 43, 68, 55], ⟨578, true, (3013/20000)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (3013/20000)⟩, ⟨127, true, (79209/500000)⟩, ⟨357, true, (21547/200000)⟩, ⟨367, true, (135553/1000000)⟩, ⟨267, true, (34709/250000)⟩, ⟨39, true, (201529/1000000)⟩, ⟨168, true, (128037/1000000)⟩, ⟨136, true, (215469/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 71, [47, 39, 14, 76, 93, 11, 40], ⟨79, true, (111487/1000000)⟩⟩, ⟨.polynomial 72, [19, 40, 87, 77, 42, 12, 41], ⟨279, true, (20493/200000)⟩⟩, ⟨.polynomial 76, [16, 63, 74, 29, 40, 25, 53], ⟨47, true, (4679/40000)⟩⟩, ⟨.polynomial 23, [12, 95, 83], ⟨34, true, (397361/1000000)⟩⟩, ⟨.polynomial 24, [96, 12, 74], ⟨48, true, (39629/125000)⟩⟩, ⟨.polynomial 65, [40, 4, 68], ⟨69, true, (170061/500000)⟩⟩, ⟨.polynomial 26, [40, 5, 67], ⟨89, true, (12353/31250)⟩⟩, ⟨.polynomial 27, [92, 11, 78], ⟨247, true, (81209/250000)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (81209/250000)⟩, ⟨89, true, (12353/31250)⟩, ⟨69, true, (170061/500000)⟩, ⟨48, true, (39629/125000)⟩, ⟨34, true, (397361/1000000)⟩, ⟨47, true, (4679/40000)⟩, ⟨279, true, (20493/200000)⟩, ⟨79, true, (111487/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 73, [12, 6, 71], ⟨269, true, (334301/1000000)⟩⟩, ⟨.polynomial 66, [49, 87, 62], ⟨139, false, (560249/1000000)⟩⟩, ⟨.polynomial 67, [12, 86, 75], ⟨359, true, (58747/200000)⟩⟩, ⟨.polynomial 29, [14, 87, 74], ⟨369, true, (321553/1000000)⟩⟩, ⟨.polynomial 31, [85, 82, 18], ⟨148, true, (314037/1000000)⟩⟩, ⟨.polynomial 32, [85, 24, 52], ⟨149, true, (360031/1000000)⟩⟩, ⟨.polynomial 33, [84, 29, 76], ⟨489, true, (330427/1000000)⟩⟩, ⟨.polynomial 36, [33], ⟨123, true, (56389/500000)⟩⟩]
def state37 : List Endpoint := [⟨123, true, (56389/500000)⟩, ⟨489, true, (330427/1000000)⟩, ⟨149, true, (360031/1000000)⟩, ⟨148, true, (314037/1000000)⟩, ⟨369, true, (321553/1000000)⟩, ⟨359, true, (58747/200000)⟩, ⟨139, false, (560249/1000000)⟩, ⟨269, true, (334301/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [41], ⟨134, false, (678097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [77, 102, 109, 53, 55, 18, 89], ⟨167, true, (102367/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [68, 84, 53, 108, 106, 85, 40], ⟨179, true, (25799/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [76, 30, 17, 11, 113, 33, 107], ⟨17, true, (97281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [77, 31, 18, 12, 107, 99, 46], ⟨378, true, (100971/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [4, 94, 28, 101, 99, 7], ⟨469, true, (72279/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 95, 29, 102, 12, 75], ⟨169, false, (494539/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [79, 1, 11, 103, 118, 55, 43], ⟨26, true, (217117/1000000)⟩⟩]
def state38 : List Endpoint := [⟨26, true, (217117/1000000)⟩, ⟨169, false, (494539/1000000)⟩, ⟨469, true, (72279/500000)⟩, ⟨378, true, (100971/500000)⟩, ⟨17, true, (97281/1000000)⟩, ⟨179, true, (25799/200000)⟩, ⟨167, true, (102367/1000000)⟩, ⟨134, false, (678097/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨26, true, (217117/1000000)⟩, ⟨169, false, (494539/1000000)⟩, ⟨469, true, (72279/500000)⟩, ⟨378, true, (100971/500000)⟩, ⟨17, true, (97281/1000000)⟩, ⟨179, true, (25799/200000)⟩, ⟨167, true, (102367/1000000)⟩, ⟨134, false, (678097/1000000)⟩, ⟨123, true, (56389/500000)⟩, ⟨489, true, (330427/1000000)⟩, ⟨148, true, (314037/1000000)⟩, ⟨369, true, (321553/1000000)⟩, ⟨359, true, (58747/200000)⟩, ⟨139, false, (560249/1000000)⟩, ⟨269, true, (334301/1000000)⟩, ⟨89, true, (12353/31250)⟩, ⟨69, true, (170061/500000)⟩, ⟨48, true, (39629/125000)⟩, ⟨34, true, (397361/1000000)⟩, ⟨47, true, (4679/40000)⟩, ⟨279, true, (20493/200000)⟩, ⟨79, true, (111487/1000000)⟩, ⟨578, true, (3013/20000)⟩, ⟨39, true, (201529/1000000)⟩, ⟨178, true, (34589/250000)⟩, ⟨139, true, (85197/500000)⟩, ⟨129, true, (35291/250000)⟩, ⟨14, true, (129623/1000000)⟩, ⟨124, false, (159727/200000)⟩, ⟨234, true, (56389/500000)⟩, ⟨145, true, (321903/1000000)⟩, ⟨25, true, (93151/250000)⟩, ⟨24, true, (100133/250000)⟩, ⟨457, true, (135903/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 29, 34, 36, 37, 38, 41, 42, 49, 55, 56, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [40, 2, 11, 64, 77, 27, 72], ⟨16, true, (10703/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,9, false⟩, [40, 46, 61, 4, 63, 10], ⟨479, true, (69037/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [40, 54, 58, 35, 34, 33, 80], ⟨27, true, (93933/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [40, 8, 1, 59, 79, 2, 19], ⟨67, true, (68147/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [41, 9, 2, 60, 21, 77, 19], ⟨78, true, (48013/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 52, 10, 11, 35, 64, 63], ⟨457, true, (68023/500000)⟩⟩, ⟨.polynomial 39, [6, 82, 75], ⟨24, true, (403117/1000000)⟩⟩, ⟨.polynomial 40, [4, 81, 74], ⟨25, true, (186933/500000)⟩⟩]
def state39 : List Endpoint := [⟨25, true, (186933/500000)⟩, ⟨24, true, (403117/1000000)⟩, ⟨457, true, (68023/500000)⟩, ⟨78, true, (48013/250000)⟩, ⟨67, true, (68147/500000)⟩, ⟨27, true, (93933/500000)⟩, ⟨479, true, (69037/500000)⟩, ⟨16, true, (10703/100000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [27, 29, 6], ⟨49, true, (45817/125000)⟩⟩, ⟨.polynomial 43, [83, 4, 31], ⟨58, true, (217851/500000)⟩⟩, ⟨.polynomial 44, [6, 31, 57], ⟨69, true, (340781/1000000)⟩⟩, ⟨.polynomial 45, [6, 32, 56], ⟨89, true, (396539/1000000)⟩⟩, ⟨.polynomial 48, [15, 72, 57], ⟨389, true, (193971/500000)⟩⟩, ⟨.polynomial 49, [7, 69, 65], ⟨145, true, (161023/500000)⟩⟩, ⟨.polynomial 50, [70, 12, 19], ⟨149, true, (360069/1000000)⟩⟩, ⟨.polynomial 51, [69, 17, 61], ⟨489, true, (165279/500000)⟩⟩]
def state40 : List Endpoint := [⟨489, true, (165279/500000)⟩, ⟨149, true, (360069/1000000)⟩, ⟨145, true, (161023/500000)⟩, ⟨389, true, (193971/500000)⟩, ⟨89, true, (396539/1000000)⟩, ⟨69, true, (340781/1000000)⟩, ⟨58, true, (217851/500000)⟩, ⟨49, true, (45817/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 52, [22, 21, 63], ⟨169, true, (162181/500000)⟩⟩, ⟨.polynomial 53, [41, 22, 62], ⟨189, true, (360351/1000000)⟩⟩, ⟨.polynomial 1, [11, 44, 96, 86, 46], ⟨29, true, (38017/250000)⟩⟩, ⟨.polynomial 54, [48, 44, 27, 81, 26], ⟨239, true, (71881/500000)⟩⟩, ⟨.polynomial 2, [91, 82, 0, 83, 59], ⟨234, true, (22583/200000)⟩⟩, ⟨.polynomial 55, [62, 28, 0, 6, 83], ⟨124, false, (398913/500000)⟩⟩, ⟨.polynomial 4, [1, 6, 90, 85, 62], ⟨248, true, (121367/1000000)⟩⟩, ⟨.polynomial 68, [87, 8, 85, 80, 30], ⟨469, true, (36141/250000)⟩⟩]
def state41 : List Endpoint := [⟨469, true, (36141/250000)⟩, ⟨248, true, (121367/1000000)⟩, ⟨124, false, (398913/500000)⟩, ⟨234, true, (22583/200000)⟩, ⟨239, true, (71881/500000)⟩, ⟨29, true, (38017/250000)⟩, ⟨189, true, (360351/1000000)⟩, ⟨169, true, (162181/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 74, [101, 9, 96, 89, 37], ⟨14, true, (130223/1000000)⟩⟩, ⟨.polynomial 6, [6, 10, 97, 93, 67], ⟨129, true, (142133/1000000)⟩⟩, ⟨.polynomial 56, [6, 11, 0, 88, 67], ⟨139, true, (171597/1000000)⟩⟩, ⟨.polynomial 8, [89, 72, 87, 11, 66], ⟨479, true, (34523/250000)⟩⟩, ⟨.polynomial 10, [84, 18, 81, 103, 38, 102, 71], ⟨178, true, (4333/31250)⟩⟩, ⟨.polynomial 60, [40, 22, 18, 8, 52, 98, 70], ⟨36, true, (213173/1000000)⟩⟩, ⟨.polynomial 13, [76, 23, 18, 99, 19, 7, 71], ⟨68, true, (66017/500000)⟩⟩, ⟨.polynomial 61, [14, 10, 42, 101, 4, 100, 72], ⟨136, true, (13481/62500)⟩⟩]
def state42 : List Endpoint := [⟨136, true, (13481/62500)⟩, ⟨68, true, (66017/500000)⟩, ⟨36, true, (213173/1000000)⟩, ⟨178, true, (4333/31250)⟩, ⟨479, true, (34523/250000)⟩, ⟨139, true, (171597/1000000)⟩, ⟨129, true, (142133/1000000)⟩, ⟨14, true, (130223/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 14, [78, 102, 14, 101, 15, 9, 73], ⟨168, true, (128181/1000000)⟩⟩, ⟨.polynomial 75, [51, 7, 95, 111, 24, 41, 11], ⟨39, true, (203499/1000000)⟩⟩, ⟨.polynomial 18, [81, 104, 54, 91, 48, 90, 71], ⟨267, true, (69573/500000)⟩⟩, ⟨.polynomial 19, [82, 100, 95, 92, 46, 91, 72], ⟨367, true, (135557/1000000)⟩⟩, ⟨.polynomial 63, [15, 85, 98, 103, 16, 30, 77], ⟨357, true, (107931/1000000)⟩⟩, ⟨.polynomial 69, [30, 42, 105, 41, 18, 93, 79], ⟨127, true, (3981/25000)⟩⟩, ⟨.polynomial 70, [104, 83, 96, 41, 50, 91, 78], ⟨578, true, (150929/1000000)⟩⟩, ⟨.polynomial 71, [57, 44, 14, 99, 116, 11, 46], ⟨79, true, (112389/1000000)⟩⟩]
def state43 : List Endpoint := [⟨79, true, (112389/1000000)⟩, ⟨578, true, (150929/1000000)⟩, ⟨127, true, (3981/25000)⟩, ⟨357, true, (107931/1000000)⟩, ⟨367, true, (135557/1000000)⟩, ⟨267, true, (69573/500000)⟩, ⟨39, true, (203499/1000000)⟩, ⟨168, true, (128181/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨79, true, (112389/1000000)⟩, ⟨578, true, (150929/1000000)⟩, ⟨127, true, (3981/25000)⟩, ⟨357, true, (107931/1000000)⟩, ⟨367, true, (135557/1000000)⟩, ⟨267, true, (69573/500000)⟩, ⟨39, true, (203499/1000000)⟩, ⟨168, true, (128181/1000000)⟩, ⟨136, true, (13481/62500)⟩, ⟨68, true, (66017/500000)⟩, ⟨36, true, (213173/1000000)⟩, ⟨178, true, (4333/31250)⟩, ⟨479, true, (34523/250000)⟩, ⟨139, true, (171597/1000000)⟩, ⟨129, true, (142133/1000000)⟩, ⟨14, true, (130223/1000000)⟩, ⟨469, true, (36141/250000)⟩, ⟨124, false, (398913/500000)⟩, ⟨234, true, (22583/200000)⟩, ⟨29, true, (38017/250000)⟩, ⟨169, true, (162181/500000)⟩, ⟨489, true, (165279/500000)⟩, ⟨145, true, (161023/500000)⟩, ⟨389, true, (193971/500000)⟩, ⟨89, true, (396539/1000000)⟩, ⟨25, true, (186933/500000)⟩, ⟨24, true, (403117/1000000)⟩, ⟨457, true, (68023/500000)⟩, ⟨78, true, (48013/250000)⟩, ⟨67, true, (68147/500000)⟩, ⟨26, true, (217117/1000000)⟩, ⟨17, true, (97281/1000000)⟩, ⟨179, true, (25799/200000)⟩, ⟨134, false, (678097/1000000)⟩, ⟨123, true, (56389/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 26, 27, 28, 32, 33, 34, 35, 36, 40, 44, 45, 47, 48, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 72, [18, 32, 71, 61, 34, 12, 33], ⟨279, true, (20531/200000)⟩⟩, ⟨.polynomial 76, [16, 47, 58, 25, 32, 22, 37], ⟨47, true, (58801/500000)⟩⟩, ⟨.polynomial 23, [12, 79, 67], ⟨34, true, (399173/1000000)⟩⟩, ⟨.polynomial 24, [80, 12, 58], ⟨48, true, (159017/500000)⟩⟩, ⟨.polynomial 65, [33, 4, 52], ⟨69, true, (341683/1000000)⟩⟩, ⟨.polynomial 26, [33, 5, 51], ⟨89, true, (397441/1000000)⟩⟩, ⟨.polynomial 27, [76, 11, 62], ⟨247, true, (162573/500000)⟩⟩, ⟨.polynomial 73, [12, 6, 55], ⟨269, true, (334801/1000000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (334801/1000000)⟩, ⟨247, true, (162573/500000)⟩, ⟨89, true, (397441/1000000)⟩, ⟨69, true, (341683/1000000)⟩, ⟨48, true, (159017/500000)⟩, ⟨34, true, (399173/1000000)⟩, ⟨47, true, (58801/500000)⟩, ⟨279, true, (20531/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 66, [41, 71, 46], ⟨139, false, (559679/1000000)⟩⟩, ⟨.polynomial 67, [12, 70, 59], ⟨359, true, (293931/1000000)⟩⟩, ⟨.polynomial 29, [14, 71, 58], ⟨369, true, (321557/1000000)⟩⟩, ⟨.polynomial 31, [69, 66, 18], ⟨148, true, (314181/1000000)⟩⟩, ⟨.polynomial 32, [69, 24, 44], ⟨149, true, (360087/1000000)⟩⟩, ⟨.polynomial 33, [68, 29, 60], ⟨489, true, (82641/250000)⟩⟩, ⟨.polynomial 36, [32], ⟨123, true, (22583/200000)⟩⟩, ⟨.polynomial 37, [37], ⟨134, false, (338977/500000)⟩⟩]
def state45 : List Endpoint := [⟨134, false, (338977/500000)⟩, ⟨123, true, (22583/200000)⟩, ⟨489, true, (82641/250000)⟩, ⟨149, true, (360087/1000000)⟩, ⟨148, true, (314181/1000000)⟩, ⟨369, true, (321557/1000000)⟩, ⟨359, true, (293931/1000000)⟩, ⟨139, false, (559679/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [61, 86, 93, 46, 47, 18, 73], ⟨167, true, (20501/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [52, 68, 46, 92, 90, 69, 37], ⟨179, true, (129041/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [60, 30, 17, 11, 97, 33, 91], ⟨17, true, (97359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [61, 31, 18, 12, 91, 83, 42], ⟨378, true, (50603/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [4, 78, 28, 85, 83, 7], ⟨469, true, (36149/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 79, 29, 86, 12, 59], ⟨169, false, (123611/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [63, 1, 11, 87, 102, 48, 41], ⟨26, true, (109177/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [64, 2, 12, 88, 101, 38, 96], ⟨16, true, (5363/50000)⟩⟩]
def state46 : List Endpoint := [⟨16, true, (5363/50000)⟩, ⟨26, true, (109177/500000)⟩, ⟨169, false, (123611/250000)⟩, ⟨469, true, (36149/250000)⟩, ⟨378, true, (50603/250000)⟩, ⟨17, true, (97359/1000000)⟩, ⟨179, true, (129041/1000000)⟩, ⟨167, true, (20501/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 4,9, false⟩, [64, 70, 85, 4, 87, 10], ⟨479, true, (138093/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [64, 78, 82, 52, 51, 50, 104], ⟨27, true, (23561/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [64, 8, 1, 83, 103, 2, 21], ⟨67, true, (68301/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [65, 9, 2, 84, 23, 101, 21], ⟨78, true, (192641/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 76, 10, 11, 50, 88, 87], ⟨457, true, (136081/1000000)⟩⟩, ⟨.polynomial 39, [6, 106, 99], ⟨24, true, (202177/500000)⟩⟩, ⟨.polynomial 40, [4, 105, 98], ⟨25, true, (46811/125000)⟩⟩, ⟨.polynomial 42, [29, 31, 6], ⟨49, true, (92021/250000)⟩⟩]
def state47 : List Endpoint := [⟨49, true, (92021/250000)⟩, ⟨25, true, (46811/125000)⟩, ⟨24, true, (202177/500000)⟩, ⟨457, true, (136081/1000000)⟩, ⟨78, true, (192641/1000000)⟩, ⟨67, true, (68301/500000)⟩, ⟨27, true, (23561/125000)⟩, ⟨479, true, (138093/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨49, true, (92021/250000)⟩, ⟨25, true, (46811/125000)⟩, ⟨24, true, (202177/500000)⟩, ⟨457, true, (136081/1000000)⟩, ⟨78, true, (192641/1000000)⟩, ⟨67, true, (68301/500000)⟩, ⟨479, true, (138093/1000000)⟩, ⟨26, true, (109177/500000)⟩, ⟨469, true, (36149/250000)⟩, ⟨378, true, (50603/250000)⟩, ⟨17, true, (97359/1000000)⟩, ⟨179, true, (129041/1000000)⟩, ⟨167, true, (20501/200000)⟩, ⟨134, false, (338977/500000)⟩, ⟨123, true, (22583/200000)⟩, ⟨148, true, (314181/1000000)⟩, ⟨369, true, (321557/1000000)⟩, ⟨359, true, (293931/1000000)⟩, ⟨139, false, (559679/1000000)⟩, ⟨269, true, (334801/1000000)⟩, ⟨34, true, (399173/1000000)⟩, ⟨279, true, (20531/200000)⟩, ⟨79, true, (112389/1000000)⟩, ⟨578, true, (150929/1000000)⟩, ⟨39, true, (203499/1000000)⟩, ⟨178, true, (4333/31250)⟩, ⟨139, true, (171597/1000000)⟩, ⟨129, true, (142133/1000000)⟩, ⟨124, false, (398913/500000)⟩, ⟨234, true, (22583/200000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 29, 31, 32, 33, 38, 43, 45, 46, 49, 50, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 43, [69, 4, 23], ⟨58, true, (43657/100000)⟩⟩, ⟨.polynomial 44, [6, 23, 43], ⟨69, true, (341991/1000000)⟩⟩, ⟨.polynomial 45, [6, 24, 42], ⟨89, true, (39803/100000)⟩⟩, ⟨.polynomial 48, [12, 58, 43], ⟨389, true, (97103/250000)⟩⟩, ⟨.polynomial 49, [7, 55, 51], ⟨145, true, (322081/1000000)⟩⟩, ⟨.polynomial 50, [56, 11, 16], ⟨149, true, (180067/500000)⟩⟩, ⟨.polynomial 51, [55, 14, 47], ⟨489, true, (82649/250000)⟩⟩, ⟨.polynomial 52, [19, 18, 49], ⟨169, true, (162273/500000)⟩⟩]
def state48 : List Endpoint := [⟨169, true, (162273/500000)⟩, ⟨489, true, (82649/250000)⟩, ⟨149, true, (180067/500000)⟩, ⟨145, true, (322081/1000000)⟩, ⟨389, true, (97103/250000)⟩, ⟨89, true, (39803/100000)⟩, ⟨69, true, (341991/1000000)⟩, ⟨58, true, (43657/100000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 53, [33, 19, 48], ⟨189, true, (360697/1000000)⟩⟩, ⟨.polynomial 1, [11, 36, 82, 72, 37], ⟨29, true, (152933/1000000)⟩⟩, ⟨.polynomial 54, [39, 36, 24, 67, 23], ⟨239, true, (144167/1000000)⟩⟩, ⟨.polynomial 2, [77, 68, 0, 69, 45], ⟨234, true, (11297/100000)⟩⟩, ⟨.polynomial 55, [48, 25, 0, 6, 69], ⟨124, false, (398803/500000)⟩⟩, ⟨.polynomial 4, [1, 6, 76, 71, 48], ⟨248, true, (121393/1000000)⟩⟩, ⟨.polynomial 68, [73, 8, 71, 66, 27], ⟨469, true, (144603/1000000)⟩⟩, ⟨.polynomial 74, [87, 9, 82, 75, 33], ⟨14, true, (65183/500000)⟩⟩]
def state49 : List Endpoint := [⟨14, true, (65183/500000)⟩, ⟨469, true, (144603/1000000)⟩, ⟨248, true, (121393/1000000)⟩, ⟨124, false, (398803/500000)⟩, ⟨234, true, (11297/100000)⟩, ⟨239, true, (144167/1000000)⟩, ⟨29, true, (152933/1000000)⟩, ⟨189, true, (360697/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 6, [6, 10, 83, 79, 53], ⟨129, true, (35629/250000)⟩⟩, ⟨.polynomial 56, [6, 11, 0, 74, 53], ⟨139, true, (86039/500000)⟩⟩, ⟨.polynomial 8, [75, 58, 73, 11, 52], ⟨479, true, (138097/1000000)⟩⟩, ⟨.polynomial 10, [70, 18, 67, 89, 34, 88, 57], ⟨178, true, (17349/125000)⟩⟩, ⟨.polynomial 60, [36, 22, 18, 8, 44, 84, 56], ⟨36, true, (42803/200000)⟩⟩, ⟨.polynomial 13, [62, 23, 18, 85, 19, 7, 57], ⟨68, true, (132501/1000000)⟩⟩, ⟨.polynomial 61, [14, 10, 38, 87, 4, 86, 58], ⟨136, true, (215793/1000000)⟩⟩, ⟨.polynomial 14, [64, 88, 14, 87, 15, 9, 59], ⟨168, true, (128253/1000000)⟩⟩]
def state50 : List Endpoint := [⟨168, true, (128253/1000000)⟩, ⟨136, true, (215793/1000000)⟩, ⟨68, true, (132501/1000000)⟩, ⟨36, true, (42803/200000)⟩, ⟨178, true, (17349/125000)⟩, ⟨479, true, (138097/1000000)⟩, ⟨139, true, (86039/500000)⟩, ⟨129, true, (35629/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 75, [44, 7, 81, 97, 24, 38, 11], ⟨39, true, (3193/15625)⟩⟩, ⟨.polynomial 18, [67, 90, 46, 77, 44, 76, 57], ⟨267, true, (139257/1000000)⟩⟩, ⟨.polynomial 63, [14, 70, 83, 88, 15, 29, 62], ⟨357, true, (21601/200000)⟩⟩, ⟨.polynomial 69, [29, 38, 90, 37, 17, 78, 64], ⟨127, true, (159613/1000000)⟩⟩, ⟨.polynomial 70, [89, 68, 81, 37, 45, 76, 63], ⟨578, true, (75523/500000)⟩⟩, ⟨.polynomial 71, [49, 40, 13, 84, 101, 10, 42], ⟨79, true, (22561/200000)⟩⟩, ⟨.polynomial 72, [18, 41, 95, 85, 44, 11, 43], ⟨279, true, (102723/1000000)⟩⟩, ⟨.polynomial 23, [10, 102, 90], ⟨34, true, (80003/200000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (80003/200000)⟩, ⟨279, true, (102723/1000000)⟩, ⟨79, true, (22561/200000)⟩, ⟨578, true, (75523/500000)⟩, ⟨127, true, (159613/1000000)⟩, ⟨357, true, (21601/200000)⟩, ⟨267, true, (139257/1000000)⟩, ⟨39, true, (3193/15625)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 24, [103, 10, 81], ⟨48, true, (318501/1000000)⟩⟩, ⟨.polynomial 65, [38, 3, 75], ⟨69, true, (342407/1000000)⟩⟩, ⟨.polynomial 26, [38, 4, 74], ⟨89, true, (199223/500000)⟩⟩, ⟨.polynomial 27, [99, 9, 85], ⟨247, true, (325257/1000000)⟩⟩, ⟨.polynomial 73, [10, 5, 78], ⟨269, true, (16749/50000)⟩⟩, ⟨.polynomial 66, [50, 94, 69], ⟨139, false, (34971/62500)⟩⟩, ⟨.polynomial 67, [11, 93, 82], ⟨359, true, (58801/200000)⟩⟩, ⟨.polynomial 31, [91, 88, 15], ⟨148, true, (314253/1000000)⟩⟩]
def state52 : List Endpoint := [⟨148, true, (314253/1000000)⟩, ⟨359, true, (58801/200000)⟩, ⟨139, false, (34971/62500)⟩, ⟨269, true, (16749/50000)⟩, ⟨247, true, (325257/1000000)⟩, ⟨89, true, (199223/500000)⟩, ⟨69, true, (342407/1000000)⟩, ⟨48, true, (318501/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨148, true, (314253/1000000)⟩, ⟨359, true, (58801/200000)⟩, ⟨139, false, (34971/62500)⟩, ⟨269, true, (16749/50000)⟩, ⟨247, true, (325257/1000000)⟩, ⟨89, true, (199223/500000)⟩, ⟨69, true, (342407/1000000)⟩, ⟨48, true, (318501/1000000)⟩, ⟨34, true, (80003/200000)⟩, ⟨279, true, (102723/1000000)⟩, ⟨79, true, (22561/200000)⟩, ⟨578, true, (75523/500000)⟩, ⟨127, true, (159613/1000000)⟩, ⟨39, true, (3193/15625)⟩, ⟨136, true, (215793/1000000)⟩, ⟨178, true, (17349/125000)⟩, ⟨479, true, (138097/1000000)⟩, ⟨139, true, (86039/500000)⟩, ⟨129, true, (35629/250000)⟩, ⟨14, true, (65183/500000)⟩, ⟨469, true, (144603/1000000)⟩, ⟨124, false, (398803/500000)⟩, ⟨234, true, (11297/100000)⟩, ⟨29, true, (152933/1000000)⟩, ⟨169, true, (162273/500000)⟩, ⟨145, true, (322081/1000000)⟩, ⟨389, true, (97103/250000)⟩, ⟨25, true, (46811/125000)⟩, ⟨24, true, (202177/500000)⟩, ⟨457, true, (136081/1000000)⟩, ⟨67, true, (68301/500000)⟩, ⟨26, true, (109177/500000)⟩, ⟨17, true, (97359/1000000)⟩, ⟨179, true, (129041/1000000)⟩, ⟨369, true, (321557/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 20, 21, 22, 23, 24, 25, 27, 28, 30, 32, 35, 36, 41, 42, 43, 45, 47, 50, 51, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 32, [56, 16, 33], ⟨149, true, (180069/500000)⟩⟩, ⟨.polynomial 33, [55, 21, 47], ⟨489, true, (330603/1000000)⟩⟩, ⟨.polynomial 36, [24], ⟨123, true, (11297/100000)⟩⟩, ⟨.polynomial 37, [28], ⟨134, false, (677919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [48, 73, 80, 35, 36, 16, 60], ⟨167, true, (20513/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [40, 55, 35, 79, 77, 56, 29], ⟨179, true, (129069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [47, 22, 15, 10, 84, 25, 78], ⟨17, true, (97379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [48, 23, 16, 11, 78, 70, 33], ⟨378, true, (3166/15625)⟩⟩]
def state53 : List Endpoint := [⟨378, true, (3166/15625)⟩, ⟨17, true, (97379/1000000)⟩, ⟨179, true, (129069/1000000)⟩, ⟨167, true, (20513/200000)⟩, ⟨134, false, (677919/1000000)⟩, ⟨123, true, (11297/100000)⟩, ⟨489, true, (330603/1000000)⟩, ⟨149, true, (180069/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [4, 65, 22, 72, 70, 7], ⟨469, true, (144611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 66, 23, 73, 11, 46], ⟨169, false, (24721/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [50, 1, 44, 74, 89, 38, 33], ⟨26, true, (54731/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [51, 2, 45, 75, 88, 30, 83], ⟨16, true, (21463/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,9, false⟩, [51, 57, 72, 4, 74, 10], ⟨479, true, (69049/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [51, 65, 69, 42, 41, 40, 91], ⟨27, true, (47197/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [51, 8, 1, 70, 90, 2, 20], ⟨67, true, (34183/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [52, 9, 2, 71, 22, 88, 20], ⟨78, true, (192919/1000000)⟩⟩]
def state54 : List Endpoint := [⟨78, true, (192919/1000000)⟩, ⟨67, true, (34183/250000)⟩, ⟨27, true, (47197/250000)⟩, ⟨479, true, (69049/500000)⟩, ⟨16, true, (21463/200000)⟩, ⟨26, true, (54731/250000)⟩, ⟨169, false, (24721/50000)⟩, ⟨469, true, (144611/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 63, 10, 11, 41, 75, 74], ⟨457, true, (136089/1000000)⟩⟩, ⟨.polynomial 39, [6, 93, 86], ⟨24, true, (101231/250000)⟩⟩, ⟨.polynomial 40, [4, 92, 85], ⟨25, true, (93697/250000)⟩⟩, ⟨.polynomial 43, [93, 3, 30], ⟨58, true, (87393/200000)⟩⟩, ⟨.polynomial 44, [5, 30, 67], ⟨69, true, (342537/1000000)⟩⟩, ⟨.polynomial 45, [5, 31, 66], ⟨89, true, (99681/250000)⟩⟩, ⟨.polynomial 48, [14, 82, 67], ⟨389, true, (24289/62500)⟩⟩, ⟨.polynomial 49, [6, 79, 75], ⟨145, true, (322089/1000000)⟩⟩]
def state55 : List Endpoint := [⟨145, true, (322089/1000000)⟩, ⟨389, true, (24289/62500)⟩, ⟨89, true, (99681/250000)⟩, ⟨69, true, (342537/1000000)⟩, ⟨58, true, (87393/200000)⟩, ⟨25, true, (93697/250000)⟩, ⟨24, true, (101231/250000)⟩, ⟨457, true, (136089/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 50, [80, 11, 18], ⟨149, true, (360167/1000000)⟩⟩, ⟨.polynomial 51, [79, 16, 71], ⟨489, true, (330611/1000000)⟩⟩, ⟨.polynomial 52, [21, 20, 73], ⟨169, true, (162317/500000)⟩⟩, ⟨.polynomial 53, [42, 21, 72], ⟨189, true, (360861/1000000)⟩⟩, ⟨.polynomial 1, [10, 46, 106, 96, 49], ⟨29, true, (153271/1000000)⟩⟩, ⟨.polynomial 54, [51, 46, 26, 91, 25], ⟨239, true, (5773/40000)⟩⟩, ⟨.polynomial 2, [101, 92, 0, 93, 69], ⟨234, true, (112991/1000000)⟩⟩, ⟨.polynomial 55, [72, 27, 0, 6, 93], ⟨124, false, (398773/500000)⟩⟩]
def state56 : List Endpoint := [⟨124, false, (398773/500000)⟩, ⟨234, true, (112991/1000000)⟩, ⟨239, true, (5773/40000)⟩, ⟨29, true, (153271/1000000)⟩, ⟨189, true, (360861/1000000)⟩, ⟨169, true, (162317/500000)⟩, ⟨489, true, (330611/1000000)⟩, ⟨149, true, (360167/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨124, false, (398773/500000)⟩, ⟨234, true, (112991/1000000)⟩, ⟨239, true, (5773/40000)⟩, ⟨29, true, (153271/1000000)⟩, ⟨189, true, (360861/1000000)⟩, ⟨169, true, (162317/500000)⟩, ⟨489, true, (330611/1000000)⟩, ⟨149, true, (360167/1000000)⟩, ⟨145, true, (322089/1000000)⟩, ⟨389, true, (24289/62500)⟩, ⟨89, true, (99681/250000)⟩, ⟨69, true, (342537/1000000)⟩, ⟨58, true, (87393/200000)⟩, ⟨25, true, (93697/250000)⟩, ⟨24, true, (101231/250000)⟩, ⟨457, true, (136089/1000000)⟩, ⟨78, true, (192919/1000000)⟩, ⟨67, true, (34183/250000)⟩, ⟨26, true, (54731/250000)⟩, ⟨378, true, (3166/15625)⟩, ⟨17, true, (97379/1000000)⟩, ⟨179, true, (129069/1000000)⟩, ⟨134, false, (677919/1000000)⟩, ⟨123, true, (11297/100000)⟩, ⟨148, true, (314253/1000000)⟩, ⟨359, true, (58801/200000)⟩, ⟨139, false, (34971/62500)⟩, ⟨269, true, (16749/50000)⟩, ⟨34, true, (80003/200000)⟩, ⟨279, true, (102723/1000000)⟩, ⟨39, true, (3193/15625)⟩, ⟨369, true, (321557/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 24, 25, 26, 28, 29, 32, 33, 34, 35, 40, 41, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 4, [1, 6, 65, 60, 37], ⟨248, true, (30351/250000)⟩⟩, ⟨.polynomial 68, [62, 8, 60, 55, 23], ⟨469, true, (28923/200000)⟩⟩, ⟨.polynomial 74, [76, 9, 71, 64, 28], ⟨14, true, (26081/200000)⟩⟩, ⟨.polynomial 6, [6, 10, 72, 68, 42], ⟨129, true, (142667/1000000)⟩⟩, ⟨.polynomial 56, [6, 11, 0, 63, 42], ⟨139, true, (43067/250000)⟩⟩, ⟨.polynomial 8, [64, 47, 62, 11, 41], ⟨479, true, (138099/1000000)⟩⟩, ⟨.polynomial 10, [59, 18, 56, 78, 30, 77, 46], ⟨178, true, (27771/200000)⟩⟩, ⟨.polynomial 60, [38, 21, 18, 8, 37, 73, 45], ⟨36, true, (214393/1000000)⟩⟩]
def state57 : List Endpoint := [⟨36, true, (214393/1000000)⟩, ⟨178, true, (27771/200000)⟩, ⟨479, true, (138099/1000000)⟩, ⟨139, true, (43067/250000)⟩, ⟨129, true, (142667/1000000)⟩, ⟨14, true, (26081/200000)⟩, ⟨469, true, (28923/200000)⟩, ⟨248, true, (30351/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 13, [51, 22, 18, 74, 19, 7, 46], ⟨68, true, (26543/200000)⟩⟩, ⟨.polynomial 61, [14, 10, 40, 76, 4, 75, 47], ⟨136, true, (26979/125000)⟩⟩, ⟨.polynomial 14, [53, 77, 14, 76, 15, 9, 48], ⟨168, true, (128287/1000000)⟩⟩, ⟨.polynomial 18, [55, 78, 40, 65, 38, 64, 45], ⟨267, true, (139297/1000000)⟩⟩, ⟨.polynomial 63, [13, 58, 71, 76, 14, 27, 50], ⟨357, true, (54017/500000)⟩⟩, ⟨.polynomial 69, [27, 34, 78, 33, 16, 66, 52], ⟨127, true, (19971/125000)⟩⟩, ⟨.polynomial 70, [77, 56, 69, 33, 39, 64, 51], ⟨578, true, (75547/500000)⟩⟩, ⟨.polynomial 71, [43, 36, 12, 72, 89, 9, 37], ⟨79, true, (112993/1000000)⟩⟩]
def state58 : List Endpoint := [⟨79, true, (112993/1000000)⟩, ⟨578, true, (75547/500000)⟩, ⟨127, true, (19971/125000)⟩, ⟨357, true, (54017/500000)⟩, ⟨267, true, (139297/1000000)⟩, ⟨168, true, (128287/1000000)⟩, ⟨136, true, (26979/125000)⟩, ⟨68, true, (26543/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 72, [17, 37, 83, 73, 39, 10, 38], ⟨279, true, (102749/1000000)⟩⟩, ⟨.polynomial 23, [9, 90, 78], ⟨34, true, (400393/1000000)⟩⟩, ⟨.polynomial 24, [91, 9, 69], ⟨48, true, (63743/200000)⟩⟩, ⟨.polynomial 65, [36, 3, 63], ⟨69, true, (13709/40000)⟩⟩, ⟨.polynomial 26, [36, 4, 62], ⟨89, true, (6233/15625)⟩⟩, ⟨.polynomial 27, [87, 9, 73], ⟨247, true, (325297/1000000)⟩⟩, ⟨.polynomial 73, [10, 5, 66], ⟨269, true, (167523/500000)⟩⟩, ⟨.polynomial 66, [45, 82, 57], ⟨139, false, (559501/1000000)⟩⟩]
def state59 : List Endpoint := [⟨139, false, (559501/1000000)⟩, ⟨269, true, (167523/500000)⟩, ⟨247, true, (325297/1000000)⟩, ⟨89, true, (6233/15625)⟩, ⟨69, true, (13709/40000)⟩, ⟨48, true, (63743/200000)⟩, ⟨34, true, (400393/1000000)⟩, ⟨279, true, (102749/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 67, [11, 81, 70], ⟨359, true, (147017/500000)⟩⟩, ⟨.polynomial 31, [79, 76, 14], ⟨148, true, (314287/1000000)⟩⟩, ⟨.polynomial 32, [79, 20, 47], ⟨149, true, (45021/125000)⟩⟩, ⟨.polynomial 33, [78, 25, 70], ⟨489, true, (66123/200000)⟩⟩, ⟨.polynomial 36, [29], ⟨123, true, (112991/1000000)⟩⟩, ⟨.polynomial 37, [37], ⟨134, false, (677911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [71, 96, 103, 48, 50, 16, 83], ⟨167, true, (102589/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [63, 78, 48, 102, 100, 79, 36], ⟨179, true, (129083/1000000)⟩⟩]
def state60 : List Endpoint := [⟨179, true, (129083/1000000)⟩, ⟨167, true, (102589/1000000)⟩, ⟨134, false, (677911/1000000)⟩, ⟨123, true, (112991/1000000)⟩, ⟨489, true, (66123/200000)⟩, ⟨149, true, (45021/125000)⟩, ⟨148, true, (314287/1000000)⟩, ⟨359, true, (147017/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [70, 26, 15, 10, 107, 29, 101], ⟨17, true, (12173/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [71, 27, 16, 11, 101, 93, 42], ⟨378, true, (50679/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [4, 88, 24, 95, 93, 7], ⟨469, true, (144617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 89, 25, 96, 11, 69], ⟨169, false, (247207/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [73, 1, 67, 97, 112, 50, 39], ⟨26, true, (219179/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [74, 2, 68, 98, 111, 34, 106], ⟨16, true, (10733/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,9, false⟩, [74, 80, 95, 4, 97, 10], ⟨479, true, (1381/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [74, 88, 92, 54, 53, 52, 114], ⟨27, true, (188929/1000000)⟩⟩]
def state61 : List Endpoint := [⟨27, true, (188929/1000000)⟩, ⟨479, true, (1381/10000)⟩, ⟨16, true, (10733/100000)⟩, ⟨26, true, (219179/1000000)⟩, ⟨169, false, (247207/500000)⟩, ⟨469, true, (144617/1000000)⟩, ⟨378, true, (50679/250000)⟩, ⟨17, true, (12173/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨27, true, (188929/1000000)⟩, ⟨479, true, (1381/10000)⟩, ⟨16, true, (10733/100000)⟩, ⟨26, true, (219179/1000000)⟩, ⟨169, false, (247207/500000)⟩, ⟨469, true, (144617/1000000)⟩, ⟨378, true, (50679/250000)⟩, ⟨17, true, (12173/125000)⟩, ⟨179, true, (129083/1000000)⟩, ⟨167, true, (102589/1000000)⟩, ⟨134, false, (677911/1000000)⟩, ⟨123, true, (112991/1000000)⟩, ⟨148, true, (314287/1000000)⟩, ⟨359, true, (147017/500000)⟩, ⟨139, false, (559501/1000000)⟩, ⟨269, true, (167523/500000)⟩, ⟨89, true, (6233/15625)⟩, ⟨69, true, (13709/40000)⟩, ⟨48, true, (63743/200000)⟩, ⟨34, true, (400393/1000000)⟩, ⟨279, true, (102749/1000000)⟩, ⟨79, true, (112993/1000000)⟩, ⟨578, true, (75547/500000)⟩, ⟨178, true, (27771/200000)⟩, ⟨139, true, (43067/250000)⟩, ⟨129, true, (142667/1000000)⟩, ⟨124, false, (398773/500000)⟩, ⟨234, true, (112991/1000000)⟩, ⟨145, true, (322089/1000000)⟩, ⟨369, true, (321557/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 33, 35, 36, 40, 41, 48, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [32, 8, 1, 51, 71, 2, 17], ⟨67, true, (136787/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [33, 9, 2, 52, 19, 69, 17], ⟨78, true, (193047/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 44, 10, 11, 30, 56, 55], ⟨457, true, (136091/1000000)⟩⟩, ⟨.polynomial 39, [6, 74, 67], ⟨24, true, (405179/1000000)⟩⟩, ⟨.polynomial 40, [4, 73, 66], ⟨25, true, (374929/1000000)⟩⟩, ⟨.polynomial 43, [74, 3, 27], ⟨58, true, (437141/1000000)⟩⟩, ⟨.polynomial 44, [5, 27, 48], ⟨69, true, (17139/50000)⟩⟩, ⟨.polynomial 45, [5, 28, 47], ⟨89, true, (1247/3125)⟩⟩]
def state62 : List Endpoint := [⟨89, true, (1247/3125)⟩, ⟨69, true, (17139/50000)⟩, ⟨58, true, (437141/1000000)⟩, ⟨25, true, (374929/1000000)⟩, ⟨24, true, (405179/1000000)⟩, ⟨457, true, (136091/1000000)⟩, ⟨78, true, (193047/1000000)⟩, ⟨67, true, (136787/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 48, [14, 63, 48], ⟨389, true, (97179/250000)⟩⟩, ⟨.polynomial 49, [6, 60, 56], ⟨145, true, (322091/1000000)⟩⟩, ⟨.polynomial 50, [61, 11, 18], ⟨149, true, (360183/1000000)⟩⟩, ⟨.polynomial 51, [60, 16, 52], ⟨489, true, (330617/1000000)⟩⟩, ⟨.polynomial 52, [21, 20, 54], ⟨169, true, (5073/15625)⟩⟩, ⟨.polynomial 53, [36, 21, 53], ⟨189, true, (180469/500000)⟩⟩, ⟨.polynomial 1, [10, 39, 87, 77, 40], ⟨29, true, (30681/200000)⟩⟩, ⟨.polynomial 54, [42, 39, 26, 72, 25], ⟨239, true, (28877/200000)⟩⟩]
def state63 : List Endpoint := [⟨239, true, (28877/200000)⟩, ⟨29, true, (30681/200000)⟩, ⟨189, true, (180469/500000)⟩, ⟨169, true, (5073/15625)⟩, ⟨489, true, (330617/1000000)⟩, ⟨149, true, (360183/1000000)⟩, ⟨145, true, (322091/1000000)⟩, ⟨389, true, (97179/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 2, [82, 73, 0, 74, 50], ⟨234, true, (112999/1000000)⟩⟩, ⟨.polynomial 4, [0, 5, 80, 75, 52], ⟨248, true, (1897/15625)⟩⟩, ⟨.polynomial 68, [77, 7, 75, 70, 28], ⟨469, true, (144619/1000000)⟩⟩, ⟨.polynomial 74, [91, 8, 86, 79, 33], ⟨14, true, (8151/62500)⟩⟩, ⟨.polynomial 6, [5, 9, 87, 83, 57], ⟨129, true, (17841/125000)⟩⟩, ⟨.polynomial 56, [5, 10, 0, 78, 57], ⟨139, true, (172343/1000000)⟩⟩, ⟨.polynomial 10, [73, 16, 70, 92, 34, 91, 60], ⟨178, true, (138883/1000000)⟩⟩, ⟨.polynomial 13, [64, 19, 15, 87, 16, 5, 59], ⟨68, true, (132811/1000000)⟩⟩]
def state64 : List Endpoint := [⟨68, true, (132811/1000000)⟩, ⟨178, true, (138883/1000000)⟩, ⟨139, true, (172343/1000000)⟩, ⟨129, true, (17841/125000)⟩, ⟨14, true, (8151/62500)⟩, ⟨469, true, (144619/1000000)⟩, ⟨248, true, (1897/15625)⟩, ⟨234, true, (112999/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 14, [65, 89, 10, 88, 11, 6, 60], ⟨168, true, (128301/1000000)⟩⟩, ⟨.polynomial 18, [67, 90, 45, 77, 40, 76, 57], ⟨267, true, (8707/62500)⟩⟩, ⟨.polynomial 69, [22, 34, 89, 33, 11, 77, 63], ⟨127, true, (159833/1000000)⟩⟩, ⟨.polynomial 70, [88, 67, 80, 33, 40, 75, 62], ⟨578, true, (75557/500000)⟩⟩, ⟨.polynomial 71, [47, 36, 8, 83, 100, 29, 38], ⟨79, true, (28269/250000)⟩⟩, ⟨.polynomial 72, [12, 37, 94, 84, 40, 30, 39], ⟨279, true, (51379/500000)⟩⟩, ⟨.polynomial 24, [101, 6, 79], ⟨48, true, (318811/1000000)⟩⟩, ⟨.polynomial 65, [30, 2, 73], ⟨69, true, (342863/1000000)⟩⟩]
def state65 : List Endpoint := [⟨69, true, (342863/1000000)⟩, ⟨48, true, (318811/1000000)⟩, ⟨279, true, (51379/500000)⟩, ⟨79, true, (28269/250000)⟩, ⟨578, true, (75557/500000)⟩, ⟨127, true, (159833/1000000)⟩, ⟨267, true, (8707/62500)⟩, ⟨168, true, (128301/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨69, true, (342863/1000000)⟩, ⟨48, true, (318811/1000000)⟩, ⟨279, true, (51379/500000)⟩, ⟨79, true, (28269/250000)⟩, ⟨578, true, (75557/500000)⟩, ⟨127, true, (159833/1000000)⟩, ⟨267, true, (8707/62500)⟩, ⟨168, true, (128301/1000000)⟩, ⟨178, true, (138883/1000000)⟩, ⟨139, true, (172343/1000000)⟩, ⟨14, true, (8151/62500)⟩, ⟨469, true, (144619/1000000)⟩, ⟨234, true, (112999/1000000)⟩, ⟨29, true, (30681/200000)⟩, ⟨169, true, (5073/15625)⟩, ⟨145, true, (322091/1000000)⟩, ⟨389, true, (97179/250000)⟩, ⟨25, true, (374929/1000000)⟩, ⟨24, true, (405179/1000000)⟩, ⟨457, true, (136091/1000000)⟩, ⟨78, true, (193047/1000000)⟩, ⟨67, true, (136787/1000000)⟩, ⟨479, true, (1381/10000)⟩, ⟨26, true, (219179/1000000)⟩, ⟨17, true, (12173/125000)⟩, ⟨369, true, (321557/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 17, 19, 22, 23, 27, 28, 29, 30, 31, 33, 35, 39, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89, 90, 91, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 26, [20, 3, 35], ⟨89, true, (399123/1000000)⟩⟩, ⟨.polynomial 27, [56, 7, 46], ⟨247, true, (5083/15625)⟩⟩, ⟨.polynomial 73, [8, 4, 39], ⟨269, true, (33507/100000)⟩⟩, ⟨.polynomial 31, [50, 47, 10], ⟨148, true, (314301/1000000)⟩⟩, ⟨.polynomial 33, [48, 15, 40], ⟨489, true, (330619/1000000)⟩⟩, ⟨.polynomial 36, [17], ⟨123, true, (112999/1000000)⟩⟩, ⟨.polynomial 37, [21], ⟨134, false, (677909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [41, 62, 69, 30, 31, 12, 53], ⟨167, true, (51299/500000)⟩⟩]
def state66 : List Endpoint := [⟨167, true, (51299/500000)⟩, ⟨134, false, (677909/1000000)⟩, ⟨123, true, (112999/1000000)⟩, ⟨489, true, (330619/1000000)⟩, ⟨148, true, (314301/1000000)⟩, ⟨269, true, (33507/100000)⟩, ⟨247, true, (5083/15625)⟩, ⟨89, true, (399123/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [34, 48, 29, 68, 66, 49, 22], ⟨179, true, (129089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [41, 20, 6, 64, 66, 60, 25], ⟨368, true, (15547/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [42, 32, 12, 8, 74, 20, 68], ⟨17, true, (48693/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [43, 33, 13, 9, 68, 62, 27], ⟨378, true, (40551/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [43, 23, 37, 64, 77, 30, 25], ⟨26, true, (54823/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [44, 24, 38, 65, 76, 23, 71], ⟨16, true, (53667/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [43, 56, 60, 33, 32, 31, 78], ⟨27, true, (188993/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [43, 6, 37, 61, 77, 1, 15], ⟨67, true, (13681/100000)⟩⟩]
def state67 : List Endpoint := [⟨67, true, (13681/100000)⟩, ⟨27, true, (188993/1000000)⟩, ⟨16, true, (53667/500000)⟩, ⟨26, true, (54823/250000)⟩, ⟨378, true, (40551/200000)⟩, ⟨17, true, (48693/500000)⟩, ⟨368, true, (15547/125000)⟩, ⟨179, true, (129089/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [44, 7, 38, 62, 17, 75, 15], ⟨78, true, (38621/200000)⟩⟩, ⟨.polynomial 39, [4, 79, 72], ⟨24, true, (101323/250000)⟩⟩, ⟨.polynomial 40, [3, 78, 71], ⟨25, true, (374993/1000000)⟩⟩, ⟨.polynomial 43, [79, 2, 23], ⟨58, true, (437219/1000000)⟩⟩, ⟨.polynomial 44, [4, 23, 57], ⟨69, true, (171443/500000)⟩⟩, ⟨.polynomial 45, [4, 24, 56], ⟨89, true, (399181/1000000)⟩⟩, ⟨.polynomial 48, [10, 70, 57], ⟨389, true, (77751/200000)⟩⟩, ⟨.polynomial 50, [69, 45, 14], ⟨149, true, (360189/1000000)⟩⟩]
def state68 : List Endpoint := [⟨149, true, (360189/1000000)⟩, ⟨389, true, (77751/200000)⟩, ⟨89, true, (399181/1000000)⟩, ⟨69, true, (171443/500000)⟩, ⟨58, true, (437219/1000000)⟩, ⟨25, true, (374993/1000000)⟩, ⟨24, true, (101323/250000)⟩, ⟨78, true, (38621/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨149, true, (360189/1000000)⟩, ⟨389, true, (77751/200000)⟩, ⟨89, true, (399181/1000000)⟩, ⟨69, true, (171443/500000)⟩, ⟨58, true, (437219/1000000)⟩, ⟨25, true, (374993/1000000)⟩, ⟨24, true, (101323/250000)⟩, ⟨67, true, (13681/100000)⟩, ⟨17, true, (48693/500000)⟩, ⟨368, true, (15547/125000)⟩, ⟨179, true, (129089/1000000)⟩, ⟨167, true, (51299/500000)⟩, ⟨134, false, (677909/1000000)⟩, ⟨123, true, (112999/1000000)⟩, ⟨489, true, (330619/1000000)⟩, ⟨148, true, (314301/1000000)⟩, ⟨269, true, (33507/100000)⟩, ⟨279, true, (51379/500000)⟩, ⟨178, true, (138883/1000000)⟩, ⟨139, true, (172343/1000000)⟩, ⟨234, true, (112999/1000000)⟩, ⟨479, true, (1381/10000)⟩, ⟨369, true, (321557/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 8, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 32, 33, 36, 46, 49, 50, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 52, [11, 10, 32], ⟨169, true, (324687/1000000)⟩⟩, ⟨.polynomial 53, [19, 11, 31], ⟨189, true, (90243/250000)⟩⟩, ⟨.polynomial 54, [22, 21, 15, 45, 14], ⟨239, true, (18051/125000)⟩⟩, ⟨.polynomial 2, [53, 46, 0, 47, 29], ⟨234, true, (56501/500000)⟩⟩, ⟨.polynomial 4, [0, 18, 51, 48, 31], ⟨248, true, (121409/1000000)⟩⟩, ⟨.polynomial 68, [50, 5, 48, 45, 17], ⟨469, true, (7231/50000)⟩⟩, ⟨.polynomial 10, [45, 10, 43, 59, 21, 58, 35], ⟨178, true, (8681/62500)⟩⟩, ⟨.polynomial 13, [38, 13, 9, 55, 10, 2, 35], ⟨68, true, (132853/1000000)⟩⟩]
def state69 : List Endpoint := [⟨68, true, (132853/1000000)⟩, ⟨178, true, (8681/62500)⟩, ⟨469, true, (7231/50000)⟩, ⟨248, true, (121409/1000000)⟩, ⟨234, true, (56501/500000)⟩, ⟨239, true, (18051/125000)⟩, ⟨189, true, (90243/250000)⟩, ⟨169, true, (324687/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 14, [39, 57, 6, 56, 7, 3, 36], ⟨168, true, (32077/250000)⟩⟩, ⟨.polynomial 18, [41, 58, 26, 49, 25, 48, 34], ⟨267, true, (139317/1000000)⟩⟩, ⟨.polynomial 77, [6, 41, 57, 19, 7, 48, 37], ⟨268, true, (65681/500000)⟩⟩, ⟨.polynomial 72, [7, 21, 60, 52, 24, 32, 23], ⟨279, true, (51381/500000)⟩⟩, ⟨.polynomial 24, [66, 4, 50], ⟨48, true, (318853/1000000)⟩⟩, ⟨.polynomial 78, [59, 1, 47], ⟨259, true, (144381/500000)⟩⟩, ⟨.polynomial 73, [4, 2, 46], ⟨269, true, (335079/1000000)⟩⟩, ⟨.polynomial 79, [8, 25, 45], ⟨189, true, (72197/200000)⟩⟩]
def state70 : List Endpoint := [⟨189, true, (72197/200000)⟩, ⟨269, true, (335079/1000000)⟩, ⟨259, true, (144381/500000)⟩, ⟨48, true, (318853/1000000)⟩, ⟨279, true, (51381/500000)⟩, ⟨268, true, (65681/500000)⟩, ⟨267, true, (139317/1000000)⟩, ⟨168, true, (32077/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [39, 51, 23, 68, 67, 52, 15], ⟨179, true, (129091/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [45, 11, 2, 65, 67, 61, 18], ⟨368, true, (6219/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [42, 49, 12, 56, 14, 68, 15], ⟨236, true, (5119/50000)⟩⟩]
def state71 : List Endpoint := [⟨236, true, (5119/50000)⟩, ⟨368, true, (6219/50000)⟩, ⟨179, true, (129091/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-77751/200000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-72197/200000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-360189/1000000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-5119/50000),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-324687/1000000),[])]
def factor7 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-129091/1000000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-48693/500000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-1381/10000),[])]
def factor11 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-132853/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-65681/500000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-321557/1000000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (4,5,1,6) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((551/1000),[]), (-1,[7]), (-1,[5, 6]), (1,[3, 6])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (4,5,7,8) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[8]), ((551/1000),[]), (1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-318853/1000000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-144381/500000),[])]
def factor31 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-51381/500000),[])]
def factor36 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2]),(-1,[4])]
def factor39 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4]),(-1,[3])]
def factor42 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation43
def factor43 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor44 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-101323/250000),[])]
def factor45 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-374993/1000000),[])]
def factor46 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-6219/50000),[])]
def factor47 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor48 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor49 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor50 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-32077/250000),[])]
def factor51 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
namespace CoordinateRelation52
def rel : Relation := Relation.quad (4,7,1,8) [6] false
end CoordinateRelation52
def factor52 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[3, 8]), (-1,[11]), (-1,[5, 10]), (1,[3, 10]), ((-449/1000),[])]
namespace CoordinateRelation53
def rel : Relation := Relation.quad (4,9,1,8) [6, 7] false
end CoordinateRelation53
def factor53 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[3, 10]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-93/125),[])]
namespace CoordinateRelation54
def rel : Relation := Relation.quad (4,9,7,8) [6] false
end CoordinateRelation54
def factor54 : Polynomial := [(1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10]), (-1,[8, 13]), (1,[13]), (1,[9, 12]), (-1,[3, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (77751/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((77751/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (72197/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((72197/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (360189/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((360189/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (5119/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((5119/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (324687/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((324687/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (129091/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((129091/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (48693/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((48693/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (1381/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((1381/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (132853/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((132853/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (65681/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((65681/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (321557/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((321557/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,1,6) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,7,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (318853/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((318853/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (144381/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((144381/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (51381/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((51381/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.contact_order
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation43.terms (by simpa [CoordinateRelation43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨24, true, (101323/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((101323/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (374993/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((374993/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (6219/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((6219/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (32077/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((32077/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,7,1,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation52.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation52.rel.index facts true).getD [] = (CoordinateRelation52.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation52.rel.terms) hs (by decide +kernel) hr
    unfold factor52
    norm_num [CoordinateRelation52.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation53.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation53.rel.index facts true).getD [] = (CoordinateRelation53.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation53.rel.terms) hs (by decide +kernel) hr
    unfold factor53
    norm_num [CoordinateRelation53.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,7,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation54.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation54.rel.index facts true).getD [] = (CoordinateRelation54.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation54.rel.terms) hs (by decide +kernel) hr
    unfold factor54
    norm_num [CoordinateRelation54.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((218061/1000000),(291341/1000000)), ((40769/200000),(358287/1000000)), ((133081/250000),(620783/1000000)), ((133081/250000),(620783/1000000)), ((133081/250000),(620783/1000000)), ((37563/62500),(42143/62500)), ((38119/62500),(82183/100000)), ((311907/1000000),(274477/500000)), ((42141/125000),(40449/100000)), ((10218/15625),(47429/62500)), ((372459/500000),1), ((218061/1000000),(265249/1000000)), ((40769/200000),(242853/1000000)), ((946317/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(90937/125000)), ((419111/1000000),(220/251)), ((33991/250000),(74633/100000)), ((140243/1000000),(164073/250000)), ((258709/500000),(220/251)), ((8223/12500),1), ((31/251),(516207/1000000)), ((31/251),(144657/500000)), ((784607/1000000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(553493/1000000)⟩, ⟨1,10,true,(8223/12500)⟩, ⟨2,12,false,(144657/500000)⟩, ⟨3,5,false,(6791/8000)⟩, ⟨4,5,false,(90937/125000)⟩, ⟨4,13,true,(784607/1000000)⟩, ⟨5,7,true,(33991/250000)⟩, ⟨6,6,true,(419111/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(572787/1000000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(90937/125000)), ((104279/200000),(220/251)), ((205377/1000000),(74633/100000)), ((122117/500000),(629477/1000000)), ((258709/500000),(842191/1000000)), ((8223/12500),1), ((31/251),(516207/1000000)), ((31/251),(144657/500000)), ((784607/1000000),1)]
def cutGroup1 : List Cut := [⟨7,8,false,(629477/1000000)⟩, ⟨8,8,true,(122117/500000)⟩, ⟨9,0,false,(572787/1000000)⟩, ⟨10,9,false,(842191/1000000)⟩, ⟨11,6,true,(258709/500000)⟩, ⟨12,7,true,(88063/500000)⟩, ⟨13,7,true,(205377/1000000)⟩, ⟨14,6,true,(104279/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(203023/500000)), ((19247/125000),(31657/55000)), ((23343/55000),(105753/125000)), ((23343/55000),(90937/125000)), ((23343/55000),(105753/125000)), ((111239/250000),(90937/125000)), ((104279/200000),(220/251)), ((205377/1000000),(149197/200000)), ((122117/500000),(629477/1000000)), ((258709/500000),(842191/1000000)), ((8223/12500),1), ((31/251),(516207/1000000)), ((19247/125000),(144657/500000)), ((784607/1000000),1)]
def cutGroup2 : List Cut := [⟨15,7,false,(149197/200000)⟩, ⟨16,3,false,(90937/125000)⟩, ⟨17,2,false,(105753/125000)⟩, ⟨18,4,false,(105753/125000)⟩, ⟨19,0,false,(203023/500000)⟩, ⟨19,5,true,(111239/250000)⟩, ⟨19,12,true,(19247/125000)⟩, ⟨20,1,true,(19247/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((134383/1000000),(203023/500000)), ((156799/1000000),(488657/1000000)), ((23343/55000),(105753/125000)), ((221179/500000),(90937/125000)), ((23343/55000),(105753/125000)), ((111239/250000),(90937/125000)), ((104279/200000),(220/251)), ((205377/1000000),(67873/100000)), ((122117/500000),(78211/125000)), ((258709/500000),(842191/1000000)), ((8223/12500),1), ((31/251),(3349/8000)), ((19247/125000),(144657/500000)), ((784607/1000000),1)]
def cutGroup3 : List Cut := [⟨21,1,false,(488657/1000000)⟩, ⟨21,3,true,(439703/1000000)⟩, ⟨22,7,false,(67873/100000)⟩, ⟨23,11,false,(3349/8000)⟩, ⟨24,8,false,(78211/125000)⟩, ⟨25,0,true,(134383/1000000)⟩, ⟨26,1,true,(156799/1000000)⟩, ⟨27,3,true,(221179/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134383/1000000),(203023/500000)), ((156799/1000000),(488657/1000000)), ((23343/55000),(168611/200000)), ((221179/500000),(90937/125000)), ((87259/200000),(105753/125000)), ((455833/1000000),(90937/125000)), ((104279/200000),(220/251)), ((205377/1000000),(67873/100000)), ((122117/500000),(78211/125000)), ((258709/500000),(842191/1000000)), ((659011/1000000),1), ((67467/500000),(408643/1000000)), ((156799/1000000),(144657/500000)), ((411527/500000),1)]
def cutGroup4 : List Cut := [⟨27,11,false,(408643/1000000)⟩, ⟨28,5,true,(455833/1000000)⟩, ⟨28,12,true,(156799/1000000)⟩, ⟨29,11,true,(67467/500000)⟩, ⟨0,13,true,(411527/500000)⟩, ⟨30,4,true,(87259/200000)⟩, ⟨31,2,false,(168611/200000)⟩, ⟨31,10,true,(659011/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((134383/1000000),(203023/500000)), ((156799/1000000),(488657/1000000)), ((23343/55000),(352159/500000)), ((442487/1000000),(90937/125000)), ((87259/200000),(105753/125000)), ((455833/1000000),(141947/200000)), ((104279/200000),(220/251)), ((205377/1000000),(67873/100000)), ((122117/500000),(586493/1000000)), ((258709/500000),(842191/1000000)), ((175953/250000),1), ((67467/500000),(100821/250000)), ((156799/1000000),(65411/250000)), ((216871/250000),1)]
def cutGroup5 : List Cut := [⟨1,10,true,(175953/250000)⟩, ⟨2,2,false,(352159/500000)⟩, ⟨2,3,true,(442487/1000000)⟩, ⟨2,12,false,(65411/250000)⟩, ⟨2,13,true,(216871/250000)⟩, ⟨4,5,false,(141947/200000)⟩, ⟨7,8,false,(586493/1000000)⟩, ⟨7,11,false,(100821/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((134383/1000000),(203023/500000)), ((156799/1000000),(488657/1000000)), ((23343/55000),(352159/500000)), ((442487/1000000),(90937/125000)), ((87259/200000),(105753/125000)), ((455833/1000000),(141947/200000)), ((104279/200000),(220/251)), ((128589/500000),(67873/100000)), ((279271/1000000),(586493/1000000)), ((108201/200000),(818001/1000000)), ((175953/250000),1), ((67467/500000),(100821/250000)), ((156799/1000000),(65411/250000)), ((216871/250000),1)]
def cutGroup6 : List Cut := [⟨8,8,true,(63743/250000)⟩, ⟨10,9,false,(818001/1000000)⟩, ⟨32,9,true,(108201/200000)⟩, ⟨33,8,true,(255713/1000000)⟩, ⟨34,7,true,(210203/1000000)⟩, ⟨35,8,true,(259561/1000000)⟩, ⟨36,8,true,(279271/1000000)⟩, ⟨12,7,true,(128589/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((169857/1000000),(203023/500000)), ((156799/1000000),(5941/12500)), ((87259/200000),(352159/500000)), ((442487/1000000),(141947/200000)), ((87259/200000),(352159/500000)), ((455833/1000000),(141947/200000)), ((282167/500000),(220/251)), ((128589/500000),(148699/250000)), ((279271/1000000),(586493/1000000)), ((108201/200000),(818001/1000000)), ((175953/250000),1), ((67467/500000),(100821/250000)), ((156799/1000000),(65411/250000)), ((216871/250000),1)]
def cutGroup7 : List Cut := [⟨14,6,true,(282167/500000)⟩, ⟨37,7,false,(632303/1000000)⟩, ⟨15,7,false,(148699/250000)⟩, ⟨16,3,false,(141947/200000)⟩, ⟨38,2,true,(87259/200000)⟩, ⟨38,4,false,(352159/500000)⟩, ⟨39,0,true,(169857/1000000)⟩, ⟨39,1,false,(5941/12500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((169857/1000000),(354291/1000000)), ((172261/1000000),(29607/62500)), ((87259/200000),(352159/500000)), ((442487/1000000),(352159/500000)), ((442487/1000000),(352159/500000)), ((525301/1000000),(141947/200000)), ((282167/500000),(220/251)), ((128589/500000),(148699/250000)), ((279271/1000000),(586493/1000000)), ((108201/200000),(818001/1000000)), ((175953/250000),1), ((169857/1000000),(100821/250000)), ((172261/1000000),(65411/250000)), ((216871/250000),1)]
def cutGroup8 : List Cut := [⟨40,1,false,(29607/62500)⟩, ⟨40,11,true,(169857/1000000)⟩, ⟨19,0,false,(354291/1000000)⟩, ⟨19,5,true,(525301/1000000)⟩, ⟨19,12,true,(172261/1000000)⟩, ⟨20,1,true,(172261/1000000)⟩, ⟨41,3,false,(352159/500000)⟩, ⟨41,4,true,(442487/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((174793/1000000),(354291/1000000)), ((172261/1000000),(220911/500000)), ((89623/200000),(352159/500000)), ((449417/1000000),(352159/500000)), ((89623/200000),(352159/500000)), ((525301/1000000),(141947/200000)), ((282167/500000),(220/251)), ((128589/500000),(148699/250000)), ((279271/1000000),(567701/1000000)), ((108201/200000),(818001/1000000)), ((175953/250000),1), ((169857/1000000),(354797/1000000)), ((172261/1000000),(65411/250000)), ((216871/250000),1)]
def cutGroup9 : List Cut := [⟨21,1,false,(47183/100000)⟩, ⟨21,3,true,(449417/1000000)⟩, ⟨42,4,true,(89623/200000)⟩, ⟨23,11,false,(354797/1000000)⟩, ⟨24,8,false,(567701/1000000)⟩, ⟨43,2,true,(89623/200000)⟩, ⟨25,0,true,(174793/1000000)⟩, ⟨25,1,false,(220911/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((174793/1000000),(354291/1000000)), ((194297/1000000),(220911/500000)), ((228209/500000),(352159/500000)), ((48871/100000),(352159/500000)), ((115653/250000),(352159/500000)), ((530237/1000000),(141947/200000)), ((282167/500000),(220/251)), ((128589/500000),(148699/250000)), ((279271/1000000),(567701/1000000)), ((108201/200000),(818001/1000000)), ((175953/250000),1), ((36469/200000),(354797/1000000)), ((3477/20000),(65411/250000)), ((216871/250000),1)]
def cutGroup10 : List Cut := [⟨44,3,true,(117431/250000)⟩, ⟨45,1,true,(194297/1000000)⟩, ⟨27,3,true,(48871/100000)⟩, ⟨28,5,true,(530237/1000000)⟩, ⟨28,12,true,(3477/20000)⟩, ⟨29,2,true,(228209/500000)⟩, ⟨29,11,true,(36469/200000)⟩, ⟨30,4,true,(115653/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((174793/1000000),(354291/1000000)), ((194297/1000000),(220911/500000)), ((228209/500000),(620783/1000000)), ((133081/250000),(352159/500000)), ((115653/250000),(352159/500000)), ((530237/1000000),(42143/62500)), ((282167/500000),(220/251)), ((33127/125000),(148699/250000)), ((279271/1000000),(567701/1000000)), ((108201/200000),(818001/1000000)), ((372459/500000),1), ((36469/200000),(354797/1000000)), ((3477/20000),(242853/1000000)), ((910593/1000000),1)]
def cutGroup11 : List Cut := [⟨31,10,true,(729191/1000000)⟩, ⟨1,10,true,(372459/500000)⟩, ⟨2,2,false,(620783/1000000)⟩, ⟨2,3,true,(133081/250000)⟩, ⟨2,12,false,(242853/1000000)⟩, ⟨2,13,true,(910593/1000000)⟩, ⟨4,5,false,(42143/62500)⟩, ⟨46,7,true,(33127/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((174793/1000000),(354291/1000000)), ((194297/1000000),(220911/500000)), ((228209/500000),(620783/1000000)), ((133081/250000),(352159/500000)), ((115653/250000),(352159/500000)), ((530237/1000000),(42143/62500)), ((282167/500000),(82183/100000)), ((75949/250000),(148699/250000)), ((42141/125000),(260523/500000)), ((623819/1000000),(803383/1000000)), ((372459/500000),1), ((36469/200000),(354797/1000000)), ((3477/20000),(242853/1000000)), ((910593/1000000),1)]
def cutGroup12 : List Cut := [⟨47,6,false,(82183/100000)⟩, ⟨7,8,false,(260523/500000)⟩, ⟨48,7,true,(138537/500000)⟩, ⟨49,9,false,(162777/200000)⟩, ⟨10,9,false,(803383/1000000)⟩, ⟨50,7,true,(75949/250000)⟩, ⟨32,9,true,(623819/1000000)⟩, ⟨33,8,true,(42141/125000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((174793/1000000),(354291/1000000)), ((194297/1000000),(220911/500000)), ((115653/250000),(620783/1000000)), ((133081/250000),(42143/62500)), ((115653/250000),(620783/1000000)), ((133081/250000),(42143/62500)), ((38119/62500),(82183/100000)), ((311907/1000000),(274477/500000)), ((42141/125000),(260523/500000)), ((623819/1000000),(159367/200000)), ((372459/500000),1), ((36469/200000),(354797/1000000)), ((3477/20000),(242853/1000000)), ((910593/1000000),1)]
def cutGroup13 : List Cut := [⟨12,7,true,(311907/1000000)⟩, ⟨14,6,true,(38119/62500)⟩, ⟨51,9,false,(159367/200000)⟩, ⟨15,7,false,(274477/500000)⟩, ⟨16,3,false,(42143/62500)⟩, ⟨16,5,true,(133081/250000)⟩, ⟨38,2,true,(115653/250000)⟩, ⟨38,4,false,(620783/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((218061/1000000),(291341/1000000)), ((40769/200000),(358287/1000000)), ((115653/250000),(620783/1000000)), ((133081/250000),(620783/1000000)), ((115653/250000),(620783/1000000)), ((37563/62500),(42143/62500)), ((38119/62500),(82183/100000)), ((311907/1000000),(274477/500000)), ((42141/125000),(260523/500000)), ((623819/1000000),(159367/200000)), ((372459/500000),1), ((218061/1000000),(354797/1000000)), ((40769/200000),(242853/1000000)), ((910593/1000000),1)]
def cutGroup14 : List Cut := [⟨39,0,true,(218061/1000000)⟩, ⟨39,1,false,(358287/1000000)⟩, ⟨40,11,true,(218061/1000000)⟩, ⟨19,0,false,(291341/1000000)⟩, ⟨19,5,true,(37563/62500)⟩, ⟨19,12,true,(40769/200000)⟩, ⟨20,1,true,(40769/200000)⟩, ⟨41,3,false,(620783/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨41,4,true,(133081/250000)⟩, ⟨23,11,false,(265249/1000000)⟩, ⟨24,8,false,(85061/200000)⟩, ⟨52,9,true,(10218/15625)⟩, ⟨53,13,true,(946317/1000000)⟩, ⟨54,8,false,(40449/100000)⟩, ⟨54,9,false,(47429/62500)⟩, ⟨43,2,true,(133081/250000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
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
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  exact coordinate_bounds p hbox hs hstate71


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (8,9,6) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-22869094281/125000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-72811436653/250000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-11467750271/50000000000))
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
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-7781765147/250000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-67382078483/200000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-139455902337/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-107271385809/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-390967462827/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-221320297/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-52595210649/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13338062169/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,7) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((236140189/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-274114117227/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,6,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-48116563233/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-63917/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-10700001251/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,6,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((109814293/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,1,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-72595113059/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((44695168051/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (7,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    change sarea (W 0) (W 4) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,6) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((153662315697/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS
  have hm := p.domain.triangle_checked (t := (3,4,9)) (sg := true)
    (ps := [6, 7]) hs (by decide +kernel)
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
      [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((671590179057/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,
    vertices,sixConfig,nConfig,sarea] at hm hcap
  nlinarith only [hm,hcap]


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmpmp
