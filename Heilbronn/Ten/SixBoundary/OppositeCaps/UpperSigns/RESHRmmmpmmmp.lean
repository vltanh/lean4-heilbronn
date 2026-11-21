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

/-! The scalar contradiction of the RE/SH route Rmmmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmmmp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (3,7,9) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false, Bracket.fact (5,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb19 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (5,7,3) true) :: (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht13 (by rfl)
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
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (332981149811/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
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
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,3,8) true (332981149811/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((332981149811/605000000000))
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
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,8,9⟩
def clause : Clause := [[(1,[25, 89]), (-1,[28, 59]), (-1,[29, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(-1,[15, 578]), (-1,[57, 158]), (1,[58, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,1,8,9⟩
def clause : Clause := [[(-1,[135, 589]), (-1,[358, 159]), (1,[359, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,7⟩
def clause : Clause := [[(-1,[12, 147]), (1,[14, 127]), (-1,[17, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,5,1⟩
def clause : Clause := [[(-1,[28, 158]), (1,[58, 128]), (-1,[18, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,5,1⟩
def clause : Clause := [[(-1,[38, 158]), (1,[58, 138]), (-1,[18, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,5,1,7⟩
def clause : Clause := [[(-1,[58, 178]), (-1,[18, 578]), (1,[78, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (1,[68, 589]), (-1,[89, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,2,5,1,9⟩
def clause : Clause := [[(-1,[258, 189]), (-1,[128, 589]), (1,[289, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,3,5,1,7⟩
def clause : Clause := [[(-1,[358, 178]), (-1,[138, 578]), (1,[378, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,5,1,6,9⟩
def clause : Clause := [[(-1,[158, 689]), (-1,[568, 189]), (1,[589, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 2 4 5 1 7
def clause : Clause := [[(1,[145, 27]), (-1,[157, 24]), (-1,[147, 25]), (-1,[457, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(1,[257, 89]), (-1,[579, 28]), (-1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 7 0 3 5 8
def clause : Clause := [[(1,[35, 278]), (-1,[358, 27]), (-1,[58, 237]), (-1,[38, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 7 0 5 8 9
def clause : Clause := [[(-1,[58, 279]), (-1,[589, 27]), (1,[89, 257]), (-1,[59, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 7 3 5 1 8
def clause : Clause := [[(1,[135, 278]), (-1,[158, 237]), (-1,[138, 257]), (-1,[358, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 7 5 1 8 9
def clause : Clause := [[(-1,[158, 279]), (1,[189, 257]), (-1,[589, 127]), (-1,[159, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 7 5 1 8 9
def clause : Clause := [[(-1,[158, 379]), (1,[189, 357]), (-1,[589, 137]), (-1,[159, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (-1,[578, 14]), (1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 8 0 4 1 6
def clause : Clause := [[(-1,[14, 568]), (1,[146, 58]), (-1,[16, 458]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 8 4 1 6 9
def clause : Clause := [[(-1,[146, 589]), (-1,[169, 458]), (1,[469, 158]), (-1,[149, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 0 5 1 8
def clause : Clause := [[(-1,[15, 678]), (1,[158, 67]), (-1,[18, 567]), (-1,[58, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(-1,[135, 689]), (1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 0 2 5 8
def clause : Clause := [[(1,[25, 789]), (-1,[258, 79]), (-1,[58, 279]), (-1,[28, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (-1,[157, 489]), (-1,[147, 589]), (1,[457, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 8 9 5 1 6 7
def clause : Clause := [[(-1,[156, 789]), (-1,[167, 589]), (1,[567, 189]), (-1,[157, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (0,2,3,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (5,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (1,2,3,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := earSupportTerms (0,2,3,8,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := earSupportTerms (5,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,8,9) 6
def clause : Clause := [[(1,[589]), (-1,[568]), (-1,[689]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(-1,[123, 369]), (-1,[236, 139]), (1,[239, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(-1,[345, 146]), (1,[134, 456]), (-1,[346, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨8,5,1,6,7⟩
def clause : Clause := [[(-1,[158, 678]), (-1,[568, 178]), (1,[578, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 7 5 1 8 9
def clause : Clause := [[(1,[158, 79]), (-1,[189, 57]), (-1,[589, 17]), (-1,[159, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 7 1 6 8 9
def clause : Clause := [[(-1,[168, 279]), (-1,[689, 127]), (1,[189, 267]), (-1,[169, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (-1,[38, 257]), (1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(-1,[235, 168]), (1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 6 8 3 5 1 9
def clause : Clause := [[(-1,[135, 689]), (-1,[159, 368]), (-1,[139, 568]), (1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.supportPent (1,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(1,[235, 136]), (-1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(1,[14, 178]), (-1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (-1,[17, 578]), (1,[78, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 4 6 0 1 7 8
def clause : Clause := [[(-1,[17, 468]), (-1,[178, 46]), (1,[78, 146]), (-1,[18, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(-1,[35, 168]), (-1,[358, 16]), (1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 6 8 2 3 5 7
def clause : Clause := [[(-1,[235, 678]), (1,[357, 268]), (-1,[257, 368]), (-1,[237, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,6,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C65.terms (by simpa [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.1
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C67.terms (by
      have h := p.upper_area.2
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 2 3 8 5 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 5 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,8,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 60, 28], ⟨127, false, (194791/500000)⟩⟩, ⟨.polynomial 1, [3, 40, 35], ⟨168, false, (46733/100000)⟩⟩, ⟨.polynomial 2, [4, 40, 35], ⟨178, false, (46733/100000)⟩⟩, ⟨.polynomial 3, [90, 79, 88, 84, 24], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [88, 80, 0, 83, 27], ⟨18, true, (107453/1000000)⟩⟩, ⟨.polynomial 5, [1, 80, 88, 81, 28], ⟨89, true, (73633/250000)⟩⟩, ⟨.polynomial 6, [93, 58, 88, 73, 26], ⟨235, true, (118859/1000000)⟩⟩, ⟨.polynomial 7, [86, 40, 84, 44, 24], ⟨157, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨157, true, (103239/1000000)⟩, ⟨235, true, (118859/1000000)⟩, ⟨89, true, (73633/250000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨178, false, (46733/100000)⟩, ⟨168, false, (46733/100000)⟩, ⟨127, false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 39, 84, 44, 10], ⟨59, true, (107811/1000000)⟩⟩, ⟨.polynomial 9, [63, 40, 61, 45, 11], ⟨359, true, (85997/500000)⟩⟩, ⟨.polynomial 10, [94, 56, 83, 75, 9], ⟨14, true, (30879/250000)⟩⟩, ⟨.polynomial 11, [6, 47, 83, 48, 11], ⟨15, true, (108021/1000000)⟩⟩, ⟨.polynomial 12, [58, 49, 57, 4, 19], ⟨178, true, (2534/15625)⟩⟩, ⟨.polynomial 13, [52, 38, 47, 42, 11], ⟨569, true, (111043/1000000)⟩⟩, ⟨.polynomial 14, [60, 47, 55, 6, 11], ⟨457, true, (29289/250000)⟩⟩, ⟨.polynomial 15, [11, 67, 91, 82, 28], ⟨38, true, (55607/500000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (55607/500000)⟩, ⟨457, true, (29289/250000)⟩, ⟨569, true, (111043/1000000)⟩, ⟨178, true, (2534/15625)⟩, ⟨15, true, (108021/1000000)⟩, ⟨14, true, (30879/250000)⟩, ⟨359, true, (85997/500000)⟩, ⟨59, true, (107811/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 53, 11, 78, 33], ⟨128, true, (115947/1000000)⟩⟩, ⟨.polynomial 17, [1, 54, 12, 69, 34], ⟨138, true, (122261/1000000)⟩⟩, ⟨.polynomial 18, [94, 5, 13, 51, 20], ⟨78, true, (169813/1000000)⟩⟩, ⟨.polynomial 19, [95, 44, 13, 53, 20], ⟨68, true, (13291/100000)⟩⟩, ⟨.polynomial 20, [82, 47, 3, 51, 22], ⟨289, true, (131283/1000000)⟩⟩, ⟨.polynomial 21, [73, 8, 3, 54, 23], ⟨378, true, (94549/1000000)⟩⟩, ⟨.polynomial 22, [59, 47, 56, 49, 23], ⟨168, true, (130821/1000000)⟩⟩, ⟨.polynomial 23, [84, 54, 2, 59, 23], ⟨259, true, (130507/1000000)⟩⟩]
def state2 : List Endpoint := [⟨259, true, (130507/1000000)⟩, ⟨168, true, (130821/1000000)⟩, ⟨378, true, (94549/1000000)⟩, ⟨289, true, (131283/1000000)⟩, ⟨68, true, (13291/100000)⟩, ⟨78, true, (169813/1000000)⟩, ⟨138, true, (122261/1000000)⟩, ⟨128, true, (115947/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 110, 70, 109, 9, 108, 31], ⟨27, true, (114051/1000000)⟩⟩, ⟨.polynomial 25, [90, 102, 71, 110, 88, 13, 44], ⟨127, true, (69243/500000)⟩⟩, ⟨.polynomial 26, [84, 103, 72, 108, 82, 14, 45], ⟨137, true, (79043/500000)⟩⟩, ⟨.polynomial 27, [73, 103, 68, 15, 72, 104, 46], ⟨178, true, (174821/1000000)⟩⟩, ⟨.polynomial 28, [60, 24, 88, 104, 4, 9, 44], ⟨257, true, (879/8000)⟩⟩, ⟨.polynomial 29, [111, 93, 82, 115, 107, 99, 44], ⟨36, true, (33103/250000)⟩⟩, ⟨.polynomial 30, [82, 5, 106, 98, 14, 1, 51], ⟨278, true, (61941/500000)⟩⟩, ⟨.polynomial 31, [107, 91, 62, 6, 22, 0, 47], ⟨257, true, (62589/500000)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (62589/500000)⟩, ⟨278, true, (61941/500000)⟩, ⟨36, true, (33103/250000)⟩, ⟨257, true, (879/8000)⟩, ⟨178, true, (174821/1000000)⟩, ⟨137, true, (79043/500000)⟩, ⟨127, true, (69243/500000)⟩, ⟨27, true, (114051/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [69, 100, 14, 0, 84, 6, 42], ⟨278, true, (135179/1000000)⟩⟩, ⟨.polynomial 33, [70, 93, 64, 7, 69, 0, 33], ⟨257, true, (33551/200000)⟩⟩, ⟨.polynomial 34, [120, 87, 98, 116, 114, 27, 45], ⟨26, true, (132859/1000000)⟩⟩, ⟨.polynomial 35, [72, 86, 66, 8, 71, 13, 35], ⟨357, true, (42551/250000)⟩⟩, ⟨.polynomial 36, [121, 82, 2, 25, 113, 101, 43], ⟨27, true, (74827/500000)⟩⟩, ⟨.polynomial 37, [119, 83, 1, 26, 114, 95, 44], ⟨37, true, (6947/40000)⟩⟩, ⟨.polynomial 38, [115, 83, 71, 27, 114, 84, 45], ⟨78, true, (54271/250000)⟩⟩, ⟨.polynomial 39, [28, 73, 113, 87, 119, 76, 56], ⟨146, true, (96609/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (96609/1000000)⟩, ⟨78, true, (54271/250000)⟩, ⟨37, true, (6947/40000)⟩, ⟨27, true, (74827/500000)⟩, ⟨357, true, (42551/250000)⟩, ⟨26, true, (132859/1000000)⟩, ⟨257, true, (33551/200000)⟩, ⟨278, true, (135179/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, true, (96609/1000000)⟩, ⟨78, true, (54271/250000)⟩, ⟨37, true, (6947/40000)⟩, ⟨27, true, (74827/500000)⟩, ⟨357, true, (42551/250000)⟩, ⟨26, true, (132859/1000000)⟩, ⟨257, true, (33551/200000)⟩, ⟨36, true, (33103/250000)⟩, ⟨178, true, (174821/1000000)⟩, ⟨137, true, (79043/500000)⟩, ⟨127, true, (69243/500000)⟩, ⟨168, true, (130821/1000000)⟩, ⟨68, true, (13291/100000)⟩, ⟨138, true, (122261/1000000)⟩, ⟨38, true, (55607/500000)⟩, ⟨569, true, (111043/1000000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨14, true, (30879/250000)⟩, ⟨359, true, (85997/500000)⟩, ⟨59, true, (107811/1000000)⟩, ⟨157, true, (103239/1000000)⟩, ⟨235, true, (118859/1000000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (332981149811/605000000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 10, 12, 13, 14, 17, 20, 22, 24, 26, 28, 29, 30, 31, 32, 33, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 109, 111, 112, 113, 116, 117, 120, 124, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [0, 51, 49, 64, 61, 53, 26], ⟨469, true, (93941/1000000)⟩⟩, ⟨.polynomial 41, [17, 48, 23, 55, 88, 51, 27], ⟨67, true, (25193/250000)⟩⟩, ⟨.polynomial 42, [72, 48, 15, 17, 70, 51, 28], ⟨369, true, (155943/1000000)⟩⟩, ⟨.polynomial 43, [80, 87, 90, 79, 26, 55, 47], ⟨789, true, (72529/500000)⟩⟩, ⟨.polynomial 44, [70, 0, 24, 62, 66, 55, 28], ⟨457, true, (69001/500000)⟩⟩, ⟨.polynomial 45, [62, 1, 55, 56, 25, 51, 29], ⟨567, true, (110173/1000000)⟩⟩, ⟨.polynomial 46, [11, 95, 85], ⟨24, true, (318859/1000000)⟩⟩, ⟨.polynomial 47, [10, 95, 13], ⟨25, true, (410409/1000000)⟩⟩]
def state5 : List Endpoint := [⟨25, true, (410409/1000000)⟩, ⟨24, true, (318859/1000000)⟩, ⟨567, true, (110173/1000000)⟩, ⟨457, true, (69001/500000)⟩, ⟨789, true, (72529/500000)⟩, ⟨369, true, (155943/1000000)⟩, ⟨67, true, (25193/250000)⟩, ⟨469, true, (93941/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [15, 97, 81], ⟨34, true, (79603/250000)⟩⟩, ⟨.polynomial 49, [11, 97, 13], ⟨35, true, (436879/1000000)⟩⟩, ⟨.polynomial 50, [99, 22, 69], ⟨48, true, (31891/100000)⟩⟩, ⟨.polynomial 51, [99, 9, 5], ⟨56, true, (60789/200000)⟩⟩, ⟨.polynomial 52, [51, 24, 65], ⟨56, false, (130117/200000)⟩⟩, ⟨.polynomial 53, [19, 23, 33], ⟨125, true, (10237/25000)⟩⟩, ⟨.polynomial 54, [18, 23, 34], ⟨135, true, (431529/1000000)⟩⟩, ⟨.polynomial 55, [10, 77, 35], ⟨145, true, (334241/1000000)⟩⟩]
def state6 : List Endpoint := [⟨145, true, (334241/1000000)⟩, ⟨135, true, (431529/1000000)⟩, ⟨125, true, (10237/25000)⟩, ⟨56, false, (130117/200000)⟩, ⟨56, true, (60789/200000)⟩, ⟨48, true, (31891/100000)⟩, ⟨35, true, (436879/1000000)⟩, ⟨34, true, (79603/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [16, 75, 27], ⟨148, true, (32043/100000)⟩⟩, ⟨.polynomial 57, [76, 16, 63], ⟨489, true, (279941/1000000)⟩⟩, ⟨.polynomial 58, [38, 12, 68], ⟨156, true, (76603/250000)⟩⟩, ⟨.polynomial 59, [45, 72, 30], ⟨156, false, (615509/1000000)⟩⟩, ⟨.polynomial 60, [73, 35, 66], ⟨589, true, (297043/1000000)⟩⟩, ⟨.polynomial 61, [29, 69, 17], ⟨189, true, (412879/1000000)⟩⟩, ⟨.polynomial 62, [14, 9], ⟨26, true, (74703/500000)⟩⟩, ⟨.polynomial 63, [11, 67], ⟨256, true, (49469/500000)⟩⟩]
def state7 : List Endpoint := [⟨256, true, (49469/500000)⟩, ⟨26, true, (74703/500000)⟩, ⟨189, true, (412879/1000000)⟩, ⟨589, true, (297043/1000000)⟩, ⟨156, false, (615509/1000000)⟩, ⟨156, true, (76603/250000)⟩, ⟨489, true, (279941/1000000)⟩, ⟨148, true, (32043/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [10, 4], ⟨126, true, (163107/1000000)⟩⟩, ⟨.polynomial 65, [41], ⟨13, true, (108021/1000000)⟩⟩, ⟨.polynomial 66, [10], ⟨134, false, (665759/1000000)⟩⟩, ⟨.polynomial 67, [102], ⟨135, false, (721/1000)⟩⟩, ⟨.polynomial 67, [13], ⟨345, false, (568471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 108, 118, 6, 3, 112, 2], ⟨136, false, (287/625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [74, 36, 118, 33, 44, 112, 98], ⟨378, true, (137769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [74, 107, 115, 34, 21, 52, 49], ⟨357, true, (92029/500000)⟩⟩]
def state8 : List Endpoint := [⟨357, true, (92029/500000)⟩, ⟨378, true, (137769/1000000)⟩, ⟨136, false, (287/625)⟩, ⟨345, false, (568471/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (665759/1000000)⟩, ⟨13, true, (108021/1000000)⟩, ⟨126, true, (163107/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [75, 108, 116, 35, 119, 109, 11], ⟨578, true, (70149/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [73, 92, 45, 122, 52, 96, 12], ⟨569, true, (12003/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [74, 93, 46, 123, 120, 96, 42], ⟨167, true, (20621/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [74, 2, 36, 123, 126, 56, 117], ⟨237, true, (24851/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [75, 3, 37, 124, 52, 92], ⟨157, true, (116863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [76, 4, 38, 125, 122, 92, 15], ⟨179, true, (6347/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [75, 103, 14, 117, 120, 109, 106], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [75, 39, 14, 118, 73, 67], ⟨169, false, (51451/100000)⟩⟩]
def state9 : List Endpoint := [⟨169, false, (51451/100000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨179, true, (6347/50000)⟩, ⟨157, true, (116863/1000000)⟩, ⟨237, true, (24851/250000)⟩, ⟨167, true, (20621/200000)⟩, ⟨569, true, (12003/100000)⟩, ⟨578, true, (70149/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨169, false, (51451/100000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨179, true, (6347/50000)⟩, ⟨157, true, (116863/1000000)⟩, ⟨237, true, (24851/250000)⟩, ⟨167, true, (20621/200000)⟩, ⟨569, true, (12003/100000)⟩, ⟨578, true, (70149/200000)⟩, ⟨357, true, (92029/500000)⟩, ⟨378, true, (137769/1000000)⟩, ⟨136, false, (287/625)⟩, ⟨345, false, (568471/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (665759/1000000)⟩, ⟨13, true, (108021/1000000)⟩, ⟨256, true, (49469/500000)⟩, ⟨589, true, (297043/1000000)⟩, ⟨156, true, (76603/250000)⟩, ⟨489, true, (279941/1000000)⟩, ⟨148, true, (32043/100000)⟩, ⟨145, true, (334241/1000000)⟩, ⟨125, true, (10237/25000)⟩, ⟨56, true, (60789/200000)⟩, ⟨48, true, (31891/100000)⟩, ⟨35, true, (436879/1000000)⟩, ⟨34, true, (79603/250000)⟩, ⟨25, true, (410409/1000000)⟩, ⟨24, true, (318859/1000000)⟩, ⟨789, true, (72529/500000)⟩, ⟨369, true, (155943/1000000)⟩, ⟨469, true, (93941/1000000)⟩, ⟨146, true, (96609/1000000)⟩, ⟨257, true, (33551/200000)⟩, ⟨137, true, (79043/500000)⟩, ⟨127, true, (69243/500000)⟩, ⟨168, true, (130821/1000000)⟩, ⟨138, true, (122261/1000000)⟩, ⟨38, true, (55607/500000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨14, true, (30879/250000)⟩, ⟨235, true, (118859/1000000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (332981149811/605000000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 36, 37, 39, 40, 46, 49, 50, 51, 53, 54, 56, 57, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 92, 93, 95, 96, 99, 100, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [51, 2, 81, 34, 51], ⟨127, false, (177821/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [52, 3, 82, 35, 86, 21, 71], ⟨457, true, (172999/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [53, 4, 83, 36, 17, 19, 8], ⟨567, true, (27507/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [14, 75, 78, 81, 97, 30, 29], ⟨26, true, (45469/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [15, 76, 79, 82, 18, 43, 42], ⟨16, true, (22111/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [16, 77, 80, 83, 9, 87, 37], ⟨267, true, (139967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [17, 78, 81, 84, 18, 54], ⟨156, false, (579257/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 7,9, true⟩, [57, 71, 8, 82, 80, 70, 35], ⟨679, true, (101411/1000000)⟩⟩]
def state10 : List Endpoint := [⟨679, true, (101411/1000000)⟩, ⟨156, false, (579257/1000000)⟩, ⟨267, true, (139967/1000000)⟩, ⟨16, true, (22111/200000)⟩, ⟨26, true, (45469/250000)⟩, ⟨567, true, (27507/200000)⟩, ⟨457, true, (172999/1000000)⟩, ⟨127, false, (177821/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [57, 10, 81, 41, 9, 43, 70], ⟨678, true, (102709/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [57, 12, 78, 7, 36, 35, 102], ⟨27, true, (95071/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 13, 79, 8, 35, 34, 24], ⟨37, true, (203873/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 14, 80, 9, 103, 33, 6], ⟨67, true, (132359/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [60, 15, 81, 10, 35, 102, 53], ⟨78, true, (245157/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [61, 16, 82, 11, 97, 34], ⟨127, true, (152333/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [62, 17, 83, 12, 94, 26], ⟨357, false, (40147/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [63, 18, 84, 13, 62, 61], ⟨478, false, (27811/50000)⟩⟩]
def state11 : List Endpoint := [⟨478, false, (27811/50000)⟩, ⟨357, false, (40147/100000)⟩, ⟨127, true, (152333/1000000)⟩, ⟨78, true, (245157/1000000)⟩, ⟨67, true, (132359/1000000)⟩, ⟨37, true, (203873/1000000)⟩, ⟨27, true, (95071/500000)⟩, ⟨678, true, (102709/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [64, 19, 85, 14, 87, 60], ⟨578, false, (25721/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [65, 20, 86, 15, 36, 83], ⟨178, true, (177191/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,9, false⟩, [2, 9, 85, 86, 88, 81, 34], ⟨569, true, (25423/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [64, 81, 49, 86, 96, 28, 92], ⟨367, true, (61687/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [13, 25, 17, 23, 94, 56, 21], ⟨378, true, (147709/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,5, false⟩, [65, 3, 28, 24, 59, 76], ⟨57, false, (140021/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [5, 13, 86, 19, 46, 11, 59], ⟨36, true, (192987/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,5, false⟩, [6, 14, 87, 20, 1, 78], ⟨56, false, (9276/15625)⟩⟩]
def state12 : List Endpoint := [⟨56, false, (9276/15625)⟩, ⟨36, true, (192987/1000000)⟩, ⟨57, false, (140021/500000)⟩, ⟨378, true, (147709/1000000)⟩, ⟨367, true, (61687/500000)⟩, ⟨569, true, (25423/200000)⟩, ⟨178, true, (177191/1000000)⟩, ⟨578, false, (25721/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨56, false, (9276/15625)⟩, ⟨36, true, (192987/1000000)⟩, ⟨378, true, (147709/1000000)⟩, ⟨367, true, (61687/500000)⟩, ⟨569, true, (25423/200000)⟩, ⟨178, true, (177191/1000000)⟩, ⟨578, false, (25721/50000)⟩, ⟨357, false, (40147/100000)⟩, ⟨127, true, (152333/1000000)⟩, ⟨78, true, (245157/1000000)⟩, ⟨67, true, (132359/1000000)⟩, ⟨37, true, (203873/1000000)⟩, ⟨27, true, (95071/500000)⟩, ⟨678, true, (102709/1000000)⟩, ⟨679, true, (101411/1000000)⟩, ⟨267, true, (139967/1000000)⟩, ⟨16, true, (22111/200000)⟩, ⟨26, true, (45469/250000)⟩, ⟨567, true, (27507/200000)⟩, ⟨457, true, (172999/1000000)⟩, ⟨127, false, (177821/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨179, true, (6347/50000)⟩, ⟨157, true, (116863/1000000)⟩, ⟨237, true, (24851/250000)⟩, ⟨167, true, (20621/200000)⟩, ⟨578, true, (70149/200000)⟩, ⟨357, true, (92029/500000)⟩, ⟨136, false, (287/625)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (665759/1000000)⟩, ⟨13, true, (108021/1000000)⟩, ⟨489, true, (279941/1000000)⟩, ⟨25, true, (410409/1000000)⟩, ⟨789, true, (72529/500000)⟩, ⟨369, true, (155943/1000000)⟩, ⟨146, true, (96609/1000000)⟩, ⟨257, true, (33551/200000)⟩, ⟨137, true, (79043/500000)⟩, ⟨138, true, (122261/1000000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨235, true, (118859/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (332981149811/605000000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 36, 37, 38, 42, 50, 52, 53, 55, 56, 57, 60, 62, 64, 66, 67, 68, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 99, 100, 102, 103, 104, 105, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [6, 13, 60, 18, 80, 9], ⟨68, true, (45721/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [7, 14, 61, 19, 43, 26, 77], ⟨236, true, (2483/25000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [8, 15, 62, 20, 64, 7], ⟨168, true, (170597/1000000)⟩⟩, ⟨.polynomial 68, [37, 54], ⟨28, true, (65831/500000)⟩⟩, ⟨.polynomial 69, [84, 60], ⟨258, true, (322933/1000000)⟩⟩, ⟨.polynomial 70, [22, 87, 79], ⟨24, true, (91969/250000)⟩⟩, ⟨.polynomial 71, [18, 87, 44], ⟨25, true, (450897/1000000)⟩⟩, ⟨.polynomial 72, [8, 89, 77], ⟨34, true, (378987/1000000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (378987/1000000)⟩, ⟨25, true, (450897/1000000)⟩, ⟨24, true, (91969/250000)⟩, ⟨258, true, (322933/1000000)⟩, ⟨28, true, (65831/500000)⟩, ⟨168, true, (170597/1000000)⟩, ⟨236, true, (2483/25000)⟩, ⟨68, true, (45721/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [19, 89, 36], ⟨35, true, (480931/1000000)⟩⟩, ⟨.polynomial 74, [91, 8, 72], ⟨48, true, (92221/250000)⟩⟩, ⟨.polynomial 75, [84, 25, 74], ⟨247, true, (325967/1000000)⟩⟩, ⟨.polynomial 76, [49, 19, 35], ⟨125, true, (436951/1000000)⟩⟩, ⟨.polynomial 77, [82, 15, 76], ⟨347, true, (154687/500000)⟩⟩, ⟨.polynomial 78, [41, 52, 37], ⟨135, true, (459007/1000000)⟩⟩, ⟨.polynomial 79, [82, 36, 74], ⟨358, true, (304069/1000000)⟩⟩, ⟨.polynomial 80, [54, 82, 38], ⟨139, true, (189013/500000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (189013/500000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨135, true, (459007/1000000)⟩, ⟨347, true, (154687/500000)⟩, ⟨125, true, (436951/1000000)⟩, ⟨247, true, (325967/1000000)⟩, ⟨48, true, (92221/250000)⟩, ⟨35, true, (480931/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [35, 81, 40], ⟨145, true, (191431/500000)⟩⟩, ⟨.polynomial 82, [54, 80, 14], ⟨148, true, (180103/500000)⟩⟩, ⟨.polynomial 83, [82, 81, 31], ⟨478, true, (288709/1000000)⟩⟩, ⟨.polynomial 84, [43, 37, 45], ⟨156, true, (357503/1000000)⟩⟩, ⟨.polynomial 1, [65, 0, 80], ⟨168, false, (388827/1000000)⟩⟩, ⟨.polynomial 85, [81, 25, 79], ⟨589, true, (62623/200000)⟩⟩, ⟨.polynomial 86, [48, 45, 36], ⟨169, true, (5179/15625)⟩⟩, ⟨.polynomial 87, [28, 46, 58], ⟨189, true, (449189/1000000)⟩⟩]
def state15 : List Endpoint := [⟨189, true, (449189/1000000)⟩, ⟨169, true, (5179/15625)⟩, ⟨589, true, (62623/200000)⟩, ⟨168, false, (388827/1000000)⟩, ⟨156, true, (357503/1000000)⟩, ⟨478, true, (288709/1000000)⟩, ⟨148, true, (180103/500000)⟩, ⟨145, true, (191431/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [108, 9, 15, 100, 78], ⟨235, true, (33161/250000)⟩⟩, ⟨.polynomial 88, [102, 61, 23, 9, 54], ⟨239, true, (22669/200000)⟩⟩, ⟨.polynomial 89, [98, 63, 96, 9, 57], ⟨456, true, (5873/62500)⟩⟩, ⟨.polynomial 90, [78, 57, 68, 12, 89], ⟨35, false, (431633/500000)⟩⟩, ⟨.polynomial 8, [69, 6, 108, 89, 73], ⟨59, true, (58597/500000)⟩⟩, ⟨.polynomial 10, [112, 94, 108, 104, 49], ⟨14, true, (16913/125000)⟩⟩, ⟨.polynomial 91, [62, 92, 71, 70, 60], ⟨18, true, (122293/1000000)⟩⟩, ⟨.polynomial 11, [0, 92, 109, 93, 74], ⟨15, true, (55011/500000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (55011/500000)⟩, ⟨18, true, (122293/1000000)⟩, ⟨14, true, (16913/125000)⟩, ⟨59, true, (58597/500000)⟩, ⟨35, false, (431633/500000)⟩, ⟨456, true, (5873/62500)⟩, ⟨239, true, (22669/200000)⟩, ⟨235, true, (33161/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 12, [97, 94, 14, 56, 78], ⟨178, true, (185267/1000000)⟩⟩, ⟨.polynomial 13, [13, 91, 93, 10, 12], ⟨569, true, (32957/200000)⟩⟩, ⟨.polynomial 15, [30, 19, 114, 110, 82], ⟨38, true, (24919/200000)⟩⟩, ⟨.polynomial 17, [0, 97, 4, 20, 86], ⟨138, true, (70539/500000)⟩⟩, ⟨.polynomial 92, [98, 49, 96, 3, 42], ⟨168, true, (172057/1000000)⟩⟩, ⟨.polynomial 93, [25, 2, 99, 121, 32, 69, 9], ⟨128, true, (89119/500000)⟩⟩, ⟨.polynomial 94, [63, 9, 111, 29, 12, 119, 94], ⟨379, true, (96981/1000000)⟩⟩, ⟨.polynomial 25, [114, 120, 104, 32, 28, 7, 92], ⟨127, true, (169953/1000000)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (169953/1000000)⟩, ⟨379, true, (96981/1000000)⟩, ⟨128, true, (89119/500000)⟩, ⟨168, true, (172057/1000000)⟩, ⟨138, true, (70539/500000)⟩, ⟨38, true, (24919/200000)⟩, ⟨569, true, (32957/200000)⟩, ⟨178, true, (185267/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨127, true, (169953/1000000)⟩, ⟨379, true, (96981/1000000)⟩, ⟨128, true, (89119/500000)⟩, ⟨168, true, (172057/1000000)⟩, ⟨138, true, (70539/500000)⟩, ⟨38, true, (24919/200000)⟩, ⟨569, true, (32957/200000)⟩, ⟨15, true, (55011/500000)⟩, ⟨18, true, (122293/1000000)⟩, ⟨14, true, (16913/125000)⟩, ⟨456, true, (5873/62500)⟩, ⟨235, true, (33161/250000)⟩, ⟨189, true, (449189/1000000)⟩, ⟨169, true, (5179/15625)⟩, ⟨589, true, (62623/200000)⟩, ⟨168, false, (388827/1000000)⟩, ⟨156, true, (357503/1000000)⟩, ⟨478, true, (288709/1000000)⟩, ⟨148, true, (180103/500000)⟩, ⟨145, true, (191431/500000)⟩, ⟨139, true, (189013/500000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨135, true, (459007/1000000)⟩, ⟨347, true, (154687/500000)⟩, ⟨125, true, (436951/1000000)⟩, ⟨48, true, (92221/250000)⟩, ⟨35, true, (480931/1000000)⟩, ⟨34, true, (378987/1000000)⟩, ⟨24, true, (91969/250000)⟩, ⟨258, true, (322933/1000000)⟩, ⟨236, true, (2483/25000)⟩, ⟨68, true, (45721/250000)⟩, ⟨56, false, (9276/15625)⟩, ⟨378, true, (147709/1000000)⟩, ⟨357, false, (40147/100000)⟩, ⟨78, true, (245157/1000000)⟩, ⟨67, true, (132359/1000000)⟩, ⟨37, true, (203873/1000000)⟩, ⟨27, true, (95071/500000)⟩, ⟨16, true, (22111/200000)⟩, ⟨169, false, (51451/100000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨179, true, (6347/50000)⟩, ⟨157, true, (116863/1000000)⟩, ⟨237, true, (24851/250000)⟩, ⟨167, true, (20621/200000)⟩, ⟨578, true, (70149/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (665759/1000000)⟩, ⟨489, true, (279941/1000000)⟩, ⟨146, true, (96609/1000000)⟩, ⟨257, true, (33551/200000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 35, 38, 39, 40, 42, 47, 49, 50, 51, 52, 56, 61, 62, 63, 64, 65, 66, 67, 70, 71, 73, 77, 78, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [78, 87, 73, 26, 23, 7, 62], ⟨137, true, (34271/200000)⟩⟩, ⟨.polynomial 27, [74, 87, 18, 8, 19, 88, 63], ⟨178, true, (188123/1000000)⟩⟩, ⟨.polynomial 95, [14, 89, 16, 87, 71, 37, 56], ⟨79, true, (111629/1000000)⟩⟩, ⟨.polynomial 32, [73, 47, 7, 54, 24, 3, 50], ⟨278, true, (10009/50000)⟩⟩, ⟨.polynomial 33, [74, 83, 18, 4, 73, 0, 56], ⟨257, true, (98821/500000)⟩⟩, ⟨.polynomial 96, [8, 84, 71, 5, 18, 1, 57], ⟨267, true, (142257/1000000)⟩⟩, ⟨.polynomial 35, [76, 7, 20, 5, 75, 39, 58], ⟨357, true, (19521/100000)⟩⟩, ⟨.polynomial 38, [94, 25, 53, 16, 93, 80, 62], ⟨78, true, (15799/62500)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (15799/62500)⟩, ⟨357, true, (19521/100000)⟩, ⟨267, true, (142257/1000000)⟩, ⟨257, true, (98821/500000)⟩, ⟨278, true, (10009/50000)⟩, ⟨79, true, (111629/1000000)⟩, ⟨178, true, (188123/1000000)⟩, ⟨137, true, (34271/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 97, [19, 58, 83, 89, 38, 27, 56], ⟨256, true, (135651/1000000)⟩⟩, ⟨.polynomial 98, [99, 55, 91, 96, 14, 4, 43], ⟨28, true, (16413/100000)⟩⟩, ⟨.polynomial 39, [19, 78, 49, 84, 98, 80, 70], ⟨146, true, (99723/1000000)⟩⟩, ⟨.polynomial 99, [20, 57, 84, 97, 96, 85, 65], ⟨47, true, (143743/1000000)⟩⟩, ⟨.polynomial 100, [23, 15, 36, 53, 95, 80, 59], ⟨268, true, (115203/1000000)⟩⟩, ⟨.polynomial 101, [35, 79, 82, 54, 33, 81, 28], ⟨359, true, (114221/500000)⟩⟩, ⟨.polynomial 102, [104, 81, 25, 11, 40, 93, 78], ⟨379, true, (19763/200000)⟩⟩, ⟨.polynomial 43, [44, 12, 101, 94, 5, 82, 79], ⟨789, true, (33581/200000)⟩⟩]
def state19 : List Endpoint := [⟨789, true, (33581/200000)⟩, ⟨379, true, (19763/200000)⟩, ⟨359, true, (114221/500000)⟩, ⟨268, true, (115203/1000000)⟩, ⟨47, true, (143743/1000000)⟩, ⟨146, true, (99723/1000000)⟩, ⟨28, true, (16413/100000)⟩, ⟨256, true, (135651/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 44, [35, 0, 59, 65, 89, 30, 68], ⟨457, true, (9139/50000)⟩⟩, ⟨.polynomial 45, [33, 1, 62, 31, 60, 83, 69], ⟨567, true, (74767/500000)⟩⟩, ⟨.polynomial 47, [56, 105, 13], ⟨25, true, (30049/62500)⟩⟩, ⟨.polynomial 49, [56, 106, 12], ⟨35, true, (492083/1000000)⟩⟩, ⟨.polynomial 103, [8, 107, 3], ⟨45, true, (419523/1000000)⟩⟩, ⟨.polynomial 51, [108, 57, 3], ⟨56, true, (374893/1000000)⟩⟩, ⟨.polynomial 104, [109, 14, 68], ⟨58, true, (696529/1000000)⟩⟩, ⟨.polynomial 105, [103, 14, 33], ⟨245, true, (322619/1000000)⟩⟩]
def state20 : List Endpoint := [⟨245, true, (322619/1000000)⟩, ⟨58, true, (696529/1000000)⟩, ⟨56, true, (374893/1000000)⟩, ⟨45, true, (419523/1000000)⟩, ⟨35, true, (492083/1000000)⟩, ⟨25, true, (30049/62500)⟩, ⟨567, true, (74767/500000)⟩, ⟨457, true, (9139/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨245, true, (322619/1000000)⟩, ⟨58, true, (696529/1000000)⟩, ⟨56, true, (374893/1000000)⟩, ⟨45, true, (419523/1000000)⟩, ⟨35, true, (492083/1000000)⟩, ⟨25, true, (30049/62500)⟩, ⟨457, true, (9139/50000)⟩, ⟨789, true, (33581/200000)⟩, ⟨379, true, (19763/200000)⟩, ⟨359, true, (114221/500000)⟩, ⟨268, true, (115203/1000000)⟩, ⟨146, true, (99723/1000000)⟩, ⟨28, true, (16413/100000)⟩, ⟨256, true, (135651/1000000)⟩, ⟨78, true, (15799/62500)⟩, ⟨357, true, (19521/100000)⟩, ⟨267, true, (142257/1000000)⟩, ⟨257, true, (98821/500000)⟩, ⟨79, true, (111629/1000000)⟩, ⟨178, true, (188123/1000000)⟩, ⟨137, true, (34271/200000)⟩, ⟨127, true, (169953/1000000)⟩, ⟨128, true, (89119/500000)⟩, ⟨168, true, (172057/1000000)⟩, ⟨138, true, (70539/500000)⟩, ⟨569, true, (32957/200000)⟩, ⟨15, true, (55011/500000)⟩, ⟨18, true, (122293/1000000)⟩, ⟨14, true, (16913/125000)⟩, ⟨456, true, (5873/62500)⟩, ⟨235, true, (33161/250000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨48, true, (92221/250000)⟩, ⟨34, true, (378987/1000000)⟩, ⟨24, true, (91969/250000)⟩, ⟨68, true, (45721/250000)⟩, ⟨56, false, (9276/15625)⟩, ⟨27, true, (95071/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨179, true, (6347/50000)⟩, ⟨157, true, (116863/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35, 45, 49, 51, 52, 55, 56, 62, 64, 66, 67, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 106, [67, 16, 60], ⟨247, true, (328257/1000000)⟩⟩, ⟨.polynomial 53, [18, 22, 41], ⟨125, true, (242229/500000)⟩⟩, ⟨.polynomial 107, [15, 12, 58], ⟨258, true, (171927/500000)⟩⟩, ⟨.polynomial 108, [24, 69, 42], ⟨129, true, (389893/1000000)⟩⟩, ⟨.polynomial 109, [69, 67, 33], ⟨345, true, (8749/31250)⟩⟩, ⟨.polynomial 54, [20, 25, 45], ⟨135, true, (120857/250000)⟩⟩, ⟨.polynomial 110, [26, 14, 45], ⟨139, true, (39711/100000)⟩⟩, ⟨.polynomial 55, [13, 68, 47], ⟨145, true, (392643/1000000)⟩⟩]
def state21 : List Endpoint := [⟨145, true, (392643/1000000)⟩, ⟨139, true, (39711/100000)⟩, ⟨135, true, (120857/250000)⟩, ⟨345, true, (8749/31250)⟩, ⟨129, true, (389893/1000000)⟩, ⟨258, true, (171927/500000)⟩, ⟨125, true, (242229/500000)⟩, ⟨247, true, (328257/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [19, 67, 31], ⟨148, true, (18239/50000)⟩⟩, ⟨.polynomial 60, [65, 34, 63], ⟨589, true, (70157/200000)⟩⟩, ⟨.polynomial 61, [29, 49, 17], ⟨189, true, (60371/125000)⟩⟩, ⟨.polynomial 62, [16, 47], ⟨26, true, (201777/1000000)⟩⟩, ⟨.polynomial 111, [5, 50], ⟨136, true, (98693/500000)⟩⟩, ⟨.polynomial 65, [39], ⟨13, true, (55011/500000)⟩⟩, ⟨.polynomial 66, [6], ⟨134, false, (607357/1000000)⟩⟩, ⟨.polynomial 67, [10], ⟨135, false, (22501/31250)⟩⟩]
def state22 : List Endpoint := [⟨135, false, (22501/31250)⟩, ⟨134, false, (607357/1000000)⟩, ⟨13, true, (55011/500000)⟩, ⟨136, true, (98693/500000)⟩, ⟨26, true, (201777/1000000)⟩, ⟨189, true, (60371/125000)⟩, ⟨589, true, (70157/200000)⟩, ⟨148, true, (18239/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [10], ⟨345, false, (129143/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [70, 84, 90, 5, 20, 17], ⟨456, true, (100027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [70, 84, 36, 55, 22, 48, 27], ⟨357, true, (222367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [71, 85, 37, 56, 21, 32, 44], ⟨567, true, (183931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [72, 86, 38, 57, 21, 17, 10], ⟨578, true, (403127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [73, 87, 39, 58, 56, 31, 75], ⟨678, true, (111829/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [72, 81, 57, 95, 93, 83, 41], ⟨167, true, (26187/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,4, true⟩, [72, 2, 37, 95, 74, 55], ⟨47, false, (32537/125000)⟩⟩]
def state23 : List Endpoint := [⟨47, false, (32537/125000)⟩, ⟨167, true, (26187/250000)⟩, ⟨678, true, (111829/1000000)⟩, ⟨578, true, (403127/1000000)⟩, ⟨567, true, (183931/1000000)⟩, ⟨357, true, (222367/1000000)⟩, ⟨456, true, (100027/1000000)⟩, ⟨345, false, (129143/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [73, 3, 38, 96, 73], ⟨78, false, (23773/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [74, 4, 39, 97, 100, 55, 93], ⟨237, true, (104433/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [75, 5, 40, 98, 29, 88], ⟨457, true, (202819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [76, 6, 41, 99, 53, 85], ⟨157, true, (124239/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [77, 7, 42, 100, 55, 71], ⟨178, false, (307993/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [78, 8, 43, 101, 99, 86, 18], ⟨179, true, (134377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [77, 12, 43, 97, 98, 94, 61], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [14, 13, 94, 96, 17, 59, 57], ⟨16, true, (114573/1000000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (114573/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨179, true, (134377/1000000)⟩, ⟨178, false, (307993/1000000)⟩, ⟨157, true, (124239/1000000)⟩, ⟨457, true, (202819/1000000)⟩, ⟨237, true, (104433/1000000)⟩, ⟨78, false, (23773/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨16, true, (114573/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨179, true, (134377/1000000)⟩, ⟨178, false, (307993/1000000)⟩, ⟨157, true, (124239/1000000)⟩, ⟨457, true, (202819/1000000)⟩, ⟨237, true, (104433/1000000)⟩, ⟨78, false, (23773/62500)⟩, ⟨47, false, (32537/125000)⟩, ⟨167, true, (26187/250000)⟩, ⟨678, true, (111829/1000000)⟩, ⟨578, true, (403127/1000000)⟩, ⟨567, true, (183931/1000000)⟩, ⟨357, true, (222367/1000000)⟩, ⟨456, true, (100027/1000000)⟩, ⟨345, false, (129143/250000)⟩, ⟨135, false, (22501/31250)⟩, ⟨134, false, (607357/1000000)⟩, ⟨13, true, (55011/500000)⟩, ⟨136, true, (98693/500000)⟩, ⟨589, true, (70157/200000)⟩, ⟨148, true, (18239/50000)⟩, ⟨345, true, (8749/31250)⟩, ⟨129, true, (389893/1000000)⟩, ⟨125, true, (242229/500000)⟩, ⟨247, true, (328257/1000000)⟩, ⟨58, true, (696529/1000000)⟩, ⟨35, true, (492083/1000000)⟩, ⟨25, true, (30049/62500)⟩, ⟨789, true, (33581/200000)⟩, ⟨379, true, (19763/200000)⟩, ⟨146, true, (99723/1000000)⟩, ⟨28, true, (16413/100000)⟩, ⟨257, true, (98821/500000)⟩, ⟨137, true, (34271/200000)⟩, ⟨128, true, (89119/500000)⟩, ⟨138, true, (70539/500000)⟩, ⟨569, true, (32957/200000)⟩, ⟨15, true, (55011/500000)⟩, ⟨18, true, (122293/1000000)⟩, ⟨235, true, (33161/250000)⟩, ⟨48, true, (92221/250000)⟩, ⟨34, true, (378987/1000000)⟩, ⟨24, true, (91969/250000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (43577514977/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 27, 28, 30, 31, 33, 36, 37, 39, 40, 43, 44, 49, 52, 54, 56, 57, 58, 59, 62, 64, 65, 66, 73, 74, 75, 76, 77, 78, 80, 81, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 104, 105, 106] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [15, 14, 62, 63, 6, 25, 33], ⟨267, true, (161509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [18, 32, 20, 64, 18], ⟨136, false, (207317/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 7,9, true⟩, [50, 57, 3, 64, 32, 56, 31], ⟨679, true, (53021/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 7, 63, 8, 46, 31, 74], ⟨27, true, (53747/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 8, 64, 9, 46, 31, 22], ⟨37, true, (229809/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [52, 9, 65, 10, 46, 31, 44], ⟨78, true, (134151/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [53, 10, 66, 11, 28, 22], ⟨357, false, (387843/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [54, 11, 67, 12, 54], ⟨457, false, (358343/1000000)⟩⟩]
def state25 : List Endpoint := [⟨457, false, (358343/1000000)⟩, ⟨357, false, (387843/1000000)⟩, ⟨78, true, (134151/500000)⟩, ⟨37, true, (229809/1000000)⟩, ⟨27, true, (53747/250000)⟩, ⟨679, true, (53021/500000)⟩, ⟨136, false, (207317/500000)⟩, ⟨267, true, (161509/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [55, 12, 68, 13, 69, 54], ⟨578, false, (62809/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [56, 13, 69, 14, 30, 66], ⟨178, true, (190871/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,2, false⟩, [1, 20, 65, 22, 38, 6, 42], ⟨26, true, (15251/62500)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [2, 21, 66, 23, 51, 17, 77], ⟨236, true, (103939/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [3, 22, 67, 24, 69, 2], ⟨168, true, (94891/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 2,1, true⟩, [58, 66, 50, 68, 37, 48, 36], ⟨126, true, (247867/1000000)⟩⟩, ⟨.polynomial 70, [3, 84, 79], ⟨24, true, (6719/15625)⟩⟩, ⟨.polynomial 71, [11, 84, 48], ⟨25, true, (50563/100000)⟩⟩]
def state26 : List Endpoint := [⟨25, true, (50563/100000)⟩, ⟨24, true, (6719/15625)⟩, ⟨126, true, (247867/1000000)⟩, ⟨168, true, (94891/500000)⟩, ⟨236, true, (103939/1000000)⟩, ⟨26, true, (15251/62500)⟩, ⟨178, true, (190871/1000000)⟩, ⟨578, false, (62809/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 73, [11, 85, 29], ⟨35, true, (68147/125000)⟩⟩, ⟨.polynomial 112, [86, 11, 28], ⟨58, true, (764429/1000000)⟩⟩, ⟨.polynomial 113, [83, 4, 49], ⟨124, true, (44059/100000)⟩⟩, ⟨.polynomial 75, [84, 18, 78], ⟨247, true, (347509/1000000)⟩⟩, ⟨.polynomial 78, [33, 54, 24], ⟨135, true, (517961/1000000)⟩⟩, ⟨.polynomial 79, [83, 22, 76], ⟨358, true, (38431/125000)⟩⟩, ⟨.polynomial 82, [53, 80, 9], ⟨148, true, (76501/200000)⟩⟩, ⟨.polynomial 83, [82, 81, 33], ⟨478, true, (297829/1000000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (297829/1000000)⟩, ⟨148, true, (76501/200000)⟩, ⟨358, true, (38431/125000)⟩, ⟨135, true, (517961/1000000)⟩, ⟨247, true, (347509/1000000)⟩, ⟨124, true, (44059/100000)⟩, ⟨58, true, (764429/1000000)⟩, ⟨35, true, (68147/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨478, true, (297829/1000000)⟩, ⟨148, true, (76501/200000)⟩, ⟨358, true, (38431/125000)⟩, ⟨135, true, (517961/1000000)⟩, ⟨247, true, (347509/1000000)⟩, ⟨124, true, (44059/100000)⟩, ⟨58, true, (764429/1000000)⟩, ⟨35, true, (68147/125000)⟩, ⟨25, true, (50563/100000)⟩, ⟨24, true, (6719/15625)⟩, ⟨236, true, (103939/1000000)⟩, ⟨178, true, (190871/1000000)⟩, ⟨578, false, (62809/125000)⟩, ⟨457, false, (358343/1000000)⟩, ⟨357, false, (387843/1000000)⟩, ⟨78, true, (134151/500000)⟩, ⟨27, true, (53747/250000)⟩, ⟨679, true, (53021/500000)⟩, ⟨136, false, (207317/500000)⟩, ⟨16, true, (114573/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨179, true, (134377/1000000)⟩, ⟨178, false, (307993/1000000)⟩, ⟨157, true, (124239/1000000)⟩, ⟨237, true, (104433/1000000)⟩, ⟨78, false, (23773/62500)⟩, ⟨47, false, (32537/125000)⟩, ⟨167, true, (26187/250000)⟩, ⟨678, true, (111829/1000000)⟩, ⟨578, true, (403127/1000000)⟩, ⟨567, true, (183931/1000000)⟩, ⟨135, false, (22501/31250)⟩, ⟨134, false, (607357/1000000)⟩, ⟨13, true, (55011/500000)⟩, ⟨589, true, (70157/200000)⟩, ⟨789, true, (33581/200000)⟩, ⟨146, true, (99723/1000000)⟩, ⟨28, true, (16413/100000)⟩, ⟨257, true, (98821/500000)⟩, ⟨138, true, (70539/500000)⟩, ⟨15, true, (55011/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨689, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 40, 41, 42, 44, 53, 55, 56, 57, 60, 62, 68, 70, 71, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 84, [23, 30, 27], ⟨156, true, (206459/500000)⟩⟩, ⟨.polynomial 1, [43, 0, 50], ⟨168, false, (83353/250000)⟩⟩, ⟨.polynomial 2, [25, 31, 13], ⟨158, true, (718237/1000000)⟩⟩, ⟨.polynomial 86, [30, 24, 20], ⟨169, true, (345167/1000000)⟩⟩, ⟨.polynomial 87, [15, 25, 39], ⟨189, true, (493153/1000000)⟩⟩, ⟨.polynomial 114, [63, 59, 15, 8, 23], ⟨235, true, (1507/10000)⟩⟩, ⟨.polynomial 90, [52, 37, 46, 8, 3], ⟨35, false, (831589/1000000)⟩⟩, ⟨.polynomial 8, [47, 41, 13, 57, 49], ⟨59, true, (65341/500000)⟩⟩]
def state28 : List Endpoint := [⟨59, true, (65341/500000)⟩, ⟨35, false, (831589/1000000)⟩, ⟨235, true, (1507/10000)⟩, ⟨189, true, (493153/1000000)⟩, ⟨169, true, (345167/1000000)⟩, ⟨158, true, (718237/1000000)⟩, ⟨168, false, (83353/250000)⟩, ⟨156, true, (206459/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 91, [41, 5, 48, 47, 39], ⟨18, true, (16413/125000)⟩⟩, ⟨.polynomial 115, [68, 10, 0, 62, 31], ⟨14, true, (155147/1000000)⟩⟩, ⟨.polynomial 13, [9, 58, 59, 6, 8], ⟨569, true, (42291/200000)⟩⟩, ⟨.polynomial 116, [27, 64, 70, 15, 37], ⟨127, true, (50243/250000)⟩⟩, ⟨.polynomial 117, [71, 12, 27, 65, 38], ⟨178, true, (20227/100000)⟩⟩, ⟨.polynomial 118, [73, 0, 72, 42, 38], ⟨157, true, (148019/1000000)⟩⟩, ⟨.polynomial 14, [67, 43, 14, 0, 36], ⟨457, true, (13243/50000)⟩⟩, ⟨.polynomial 14, [68, 44, 15, 1, 28], ⟨178, true, (45529/200000)⟩⟩]
def state29 : List Endpoint := [⟨178, true, (45529/200000)⟩, ⟨457, true, (13243/50000)⟩, ⟨157, true, (148019/1000000)⟩, ⟨178, true, (20227/100000)⟩, ⟨127, true, (50243/250000)⟩, ⟨569, true, (42291/200000)⟩, ⟨14, true, (155147/1000000)⟩, ⟨18, true, (16413/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 15, [53, 18, 22, 73, 60], ⟨38, true, (144821/1000000)⟩⟩, ⟨.polynomial 17, [0, 14, 8, 19, 63], ⟨138, true, (16473/100000)⟩⟩, ⟨.polynomial 18, [24, 2, 9, 47, 60], ⟨78, true, (54079/200000)⟩⟩, ⟨.polynomial 92, [16, 47, 68, 3, 31], ⟨168, true, (100991/500000)⟩⟩, ⟨.polynomial 24, [6, 29, 73, 28, 5, 82, 63], ⟨27, true, (235077/1000000)⟩⟩, ⟨.polynomial 95, [16, 81, 55, 80, 71, 2, 63], ⟨79, true, (123471/1000000)⟩⟩, ⟨.polynomial 30, [24, 1, 28, 46, 5, 60, 15], ⟨278, true, (13583/62500)⟩⟩, ⟨.polynomial 31, [29, 79, 57, 2, 15, 0, 68], ⟨257, true, (207593/1000000)⟩⟩]
def state30 : List Endpoint := [⟨257, true, (207593/1000000)⟩, ⟨278, true, (13583/62500)⟩, ⟨79, true, (123471/1000000)⟩, ⟨27, true, (235077/1000000)⟩, ⟨168, true, (100991/500000)⟩, ⟨78, true, (54079/200000)⟩, ⟨138, true, (16473/100000)⟩, ⟨38, true, (144821/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨257, true, (207593/1000000)⟩, ⟨79, true, (123471/1000000)⟩, ⟨27, true, (235077/1000000)⟩, ⟨168, true, (100991/500000)⟩, ⟨138, true, (16473/100000)⟩, ⟨38, true, (144821/1000000)⟩, ⟨178, true, (45529/200000)⟩, ⟨127, true, (50243/250000)⟩, ⟨569, true, (42291/200000)⟩, ⟨14, true, (155147/1000000)⟩, ⟨18, true, (16413/125000)⟩, ⟨235, true, (1507/10000)⟩, ⟨158, true, (718237/1000000)⟩, ⟨156, true, (206459/500000)⟩, ⟨148, true, (76501/200000)⟩, ⟨358, true, (38431/125000)⟩, ⟨124, true, (44059/100000)⟩, ⟨58, true, (764429/1000000)⟩, ⟨35, true, (68147/125000)⟩, ⟨236, true, (103939/1000000)⟩, ⟨357, false, (387843/1000000)⟩, ⟨16, true, (114573/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨237, true, (104433/1000000)⟩, ⟨78, false, (23773/62500)⟩, ⟨678, true, (111829/1000000)⟩, ⟨578, true, (403127/1000000)⟩, ⟨135, false, (22501/31250)⟩, ⟨134, false, (607357/1000000)⟩, ⟨589, true, (70157/200000)⟩, ⟨146, true, (99723/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨689, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 2, 3, 4, 6, 7, 8, 12, 13, 14, 15, 18, 21, 23, 25, 26, 29, 30, 31, 34, 38, 43, 44, 48, 49, 52, 53, 55, 56, 58, 60, 65, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 32, [12, 23, 4, 0, 15, 7, 27], ⟨278, true, (237479/1000000)⟩⟩, ⟨.polynomial 33, [13, 44, 30, 8, 38, 0, 32], ⟨257, true, (28873/125000)⟩⟩, ⟨.polynomial 38, [47, 16, 28, 11, 19, 42, 34], ⟨78, true, (146989/500000)⟩⟩, ⟨.polynomial 38, [48, 17, 29, 12, 20, 43, 27], ⟨145, true, (88971/200000)⟩⟩, ⟨.polynomial 97, [15, 34, 45, 20, 23, 0, 32], ⟨256, true, (168337/1000000)⟩⟩, ⟨.polynomial 119, [49, 43, 11, 51, 15, 44, 29], ⟨146, true, (110501/1000000)⟩⟩, ⟨.polynomial 120, [24, 9, 21, 27, 11, 19, 39], ⟨136, true, (117023/500000)⟩⟩, ⟨.polynomial 121, [18, 32, 5, 29, 30, 43, 27], ⟨268, true, (140823/1000000)⟩⟩]
def state31 : List Endpoint := [⟨268, true, (140823/1000000)⟩, ⟨136, true, (117023/500000)⟩, ⟨146, true, (110501/1000000)⟩, ⟨256, true, (168337/1000000)⟩, ⟨145, true, (88971/200000)⟩, ⟨78, true, (146989/500000)⟩, ⟨257, true, (28873/125000)⟩, ⟨278, true, (237479/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨268, true, (140823/1000000)⟩, ⟨136, true, (117023/500000)⟩, ⟨146, true, (110501/1000000)⟩, ⟨256, true, (168337/1000000)⟩, ⟨78, true, (146989/500000)⟩, ⟨79, true, (123471/1000000)⟩, ⟨27, true, (235077/1000000)⟩, ⟨168, true, (100991/500000)⟩, ⟨569, true, (42291/200000)⟩, ⟨14, true, (155147/1000000)⟩, ⟨578, true, (403127/1000000)⟩, ⟨58, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨689, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 5, 9, 10, 11, 16, 17, 34, 41, 42, 43, 44, 46, 48, 50, 51, 53] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 104, [19, 4, 10], ⟨58, true, (158021/200000)⟩⟩, ⟨.polynomial 107, [4, 1, 15], ⟨258, true, (5027/12500)⟩⟩, ⟨.polynomial 122, [19, 3, 4], ⟨134, true, (437547/1000000)⟩⟩, ⟨.polynomial 56, [5, 18, 10], ⟨148, true, (405483/1000000)⟩⟩, ⟨.polynomial 60, [18, 12, 17], ⟨589, true, (79491/200000)⟩⟩, ⟨.polynomial 66, [2], ⟨145, false, (562453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [18, 24, 11, 12, 5, 4, 1], ⟨578, true, (230953/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,1, false⟩, [18, 0, 11, 26, 16, 1, 3], ⟨147, false, (81581/1000000)⟩⟩]
def state32 : List Endpoint := [⟨147, false, (81581/1000000)⟩, ⟨578, true, (230953/500000)⟩, ⟨145, false, (562453/1000000)⟩, ⟨589, true, (79491/200000)⟩, ⟨148, true, (405483/1000000)⟩, ⟨134, true, (437547/1000000)⟩, ⟨258, true, (5027/12500)⟩, ⟨58, true, (158021/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hFPR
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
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
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  exact false_of_endpoints (index := areaIndex (4,1,7))
    (l := 24) (u := 0) (low := (93/1000)) (high := (81581/1000000))
    hstate32 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : False := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hBEP hBFP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmmmp
